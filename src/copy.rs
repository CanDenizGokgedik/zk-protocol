//! Encrypted copies of a relay's log at the other relays. A relay that lost its log cannot vote without knowing its old votes (`witness.rs`); to come back it needs the file itself.
//!
//! - A relay running with `--copies` pulls the others' logs as they grow and keeps them. It sees only encrypted bytes: the key is derived from the log owner's signing key.
//! - `zkp restore` asks for the copies, decrypts them, checks the hash chain and picks the most advanced one. The holder is not trusted: an altered copy does not decrypt,
//!   and a short copy leaves the number low at startup, which silences the relay.
//! - With `--strict`, a relay acknowledges another's number only once its copy contains that number: the log behind every answer is in at least `n-1-f` copies.
use crate::{link::Link, node::Network, relay::num, wire::*};
use chacha20poly1305::{aead::{Aead, KeyInit, Payload}, XChaCha20Poly1305};
use ed25519_dalek::{Signer, SigningKey};
use std::{collections::{HashMap, HashSet}, fs::{File, OpenOptions}, io::{Read, Seek, SeekFrom, Write}, path::{Path, PathBuf}, sync::{Arc, Condvar, Mutex}, time::{Duration, Instant}};
type R<T> = Result<T, String>;

/// Bytes carried per message; fits in a message when written in hex
const CHUNK: u64 = 28 << 10;
/// Most bytes kept for one file of one relay: a malicious relay cannot fill the disk.
pub const MOST: u64 = 4 << 30;
/// Pieces requested in a row without waiting for answers: so that latency does not set the speed for a distant relay
const AHEAD: u64 = 12;
/// A relay that has not asked for the log for this long is treated as down or keeping no copy.
const RECENT: Duration = Duration::from_secs(5);
/// Compaction waits for copy holders at most this long.
pub const PATIENCE: Duration = Duration::from_secs(120);
const NONCE: usize = 24;
const TAG: usize = 16;

/// The relay that owns the log
pub struct Owner { files: Vec<PathBuf>, c: XChaCha20Poly1305, tag: String, soon: Mutex<Soon>, key: SigningKey, /** last known position of each copy holder: (identity, position) */ at: Mutex<HashMap<usize, (String, u64)>> }
/// During compaction the new file is copied before it takes over; otherwise strict mode could not answer until the copy was fetched from scratch.
#[derive(Default)]
struct Soon { /** copy holders and their last requests */ seen: HashMap<usize, Instant>, next: HashMap<usize, PathBuf>, /** (file, relay): who reached the end of the new file */ done: HashSet<(usize, usize)> }
fn stmt(verb: &str, net: &str, from: usize, to: usize, file: usize, at: u64) -> String { format!("zkp-v0|{verb}|{net}|{from}|{to}|{file}|{at}") }
/// The signature of the number does not cover the data; the data is signed too, otherwise anyone knowing the number could append garbage to the copy.
fn pushed(net: &str, to: usize, gen: &str, at: u64, count: u64, data: &str) -> String { format!("zkp-v0|PUSH|{net}|{to}|{gen}|{at}|{count}|{}", hex(&crate::web::hash(&[data.as_bytes()]))) }
/// Only relays of the network may ask: the growth of the log shows when votes arrive.
fn ask(verb: &str, net: &Network, key: &SigningKey, from: usize, to: usize, file: usize, at: u64) -> Msg {
    Msg::new(&format!("{verb} zkp://net/relay")).with("from", from.to_string()).with("file", file.to_string()).with("at", at.to_string()).with("sig", hex(&key.sign(stmt(verb, &net.id, from, to, file, at).as_bytes()).to_bytes()))
}
/// Asking relay, file, position
fn asked(verb: &str, net: &Network, me: usize, m: &Msg) -> R<(usize, usize, u64)> {
    let (from, file, at) = (num::<usize>(m, "from")?, num::<usize>(m, "file")?, num(m, "at")?);
    if from >= net.p.n || !net.p.sig_ok(from, &stmt(verb, &net.id, from, me, file, at), m.get("sig")?) { return Err("403 NOT_A_RELAY".into()); }
    Ok((from, file, at))
}
/// Identity of the file: compaction writes a new file, so the copy starts over.
fn gen(m: &std::fs::Metadata) -> String {
    use std::os::unix::fs::MetadataExt;
    let born = m.created().ok().and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok()).map_or(0, |d| d.as_nanos());
    hex(&crate::web::hash(&[b"zkp-copy-gen", &m.ino().to_be_bytes(), &born.to_be_bytes()])[..16])
}
fn part(f: &mut File, at: u64, most: u64) -> std::io::Result<Vec<u8>> { let mut b = vec![]; f.seek(SeekFrom::Start(at))?; f.take(most).read_to_end(&mut b)?; Ok(b) }
impl Owner {
    pub fn new(net: &str, key: &SigningKey, files: Vec<PathBuf>) -> Owner { Owner { files, c: XChaCha20Poly1305::new(&crate::web::hash(&[b"zkp-copy-v1", net.as_bytes(), &key.to_bytes()]).into()), tag: format!("{net}|{}", hex(key.verifying_key().as_bytes())), soon: Mutex::default(), key: key.clone(), at: Mutex::default() } }
    /// `at` will replace `file`: waits, at most `most`, until everyone who asked for the log within `RECENT` has it.
    pub fn prepare(&self, file: usize, at: &Path, most: Duration) {
        let t = Instant::now();
        { let mut s = self.soon.lock().unwrap(); s.done.retain(|d| d.0 != file); s.next.insert(file, at.into()); }
        while t.elapsed() < most {
            let s = self.soon.lock().unwrap();
            if s.seen.iter().all(|(j, x)| x.elapsed() > RECENT || s.done.contains(&(file, *j))) { return; }
            drop(s);
            std::thread::sleep(Duration::from_millis(50));
        }
    }
    fn aad(&self, file: usize, gen: &str, at: u64) -> Vec<u8> { format!("{}|{file}|{gen}|{at}", self.tag).into_bytes() }
    /// `LOG`: the part of the log after `at`, encrypted. `count`: records on disk before the file was read.
    pub fn answer(&self, net: &Network, me: usize, m: &Msg, count: u64) -> R<Msg> {
        let (from, file, at) = asked("LOG", net, me, m)?;
        let early = m.get("next").is_ok();
        let next = { let mut s = self.soon.lock().unwrap(); s.seen.insert(from, Instant::now()); s.next.get(&file).cloned() };
        let path = if early { next.as_ref().ok_or("404 NO_NEXT")? } else { self.files.get(file).ok_or("404 NO_FILE")? };
        let mut f = File::open(path).map_err(|_| if early { "404 NO_NEXT" } else { "500 STORAGE" })?;
        let meta = f.metadata().map_err(|_| "500 STORAGE")?;
        let g = gen(&meta);
        let at = if m.get("gen").is_ok_and(|x| x == g) && at <= meta.len() { at } else { 0 };
        let b = part(&mut f, at, CHUNK).map_err(|_| "500 STORAGE")?;
        if early && at > 0 && b.is_empty() { self.soon.lock().unwrap().done.insert((file, from)); }
        if file == 0 && !early { self.at.lock().unwrap().insert(from, (g.clone(), at + b.len() as u64)); }
        let sealed = self.seal(file, &g, at, &b)?;
        let a = Msg::new("200 OK").with("gen", g).with("at", at.to_string()).with("count", count.to_string());
        let a = if !early && next.is_some_and(|p| p.exists()) { a.with("next", "1") } else { a };
        let a = if b.is_empty() { a } else { a.with("data", hex(&sealed)) };
        Ok(if at + (b.len() as u64) < meta.len() { a.with("more", "1") } else { a })
    }
    fn seal(&self, file: usize, gen: &str, at: u64, b: &[u8]) -> R<Vec<u8>> {
        let mut nonce = [0u8; NONCE];
        rand::RngCore::fill_bytes(&mut rand::rngs::OsRng, &mut nonce);
        let c = self.c.encrypt(&nonce.into(), Payload { msg: b, aad: &self.aad(file, gen, at) }).map_err(|_| "500 SEAL")?;
        Ok([&nonce[..], &c].concat())
    }
    /// In strict mode new records travel to `to` along with the number (`MARK`): the copy holder does not ask separately, which saves a round trip.
    /// Only a speedup: if the position does not match or the piece is large, the holder asks with `LOG`. `count` was on disk before the file was read.
    pub fn push(&self, net: &str, to: usize, count: u64, m: Msg) -> Msg {
        let go = || -> Option<Msg> {
            if self.files.len() != 1 { return None; } // one number cannot describe two files at once
            let mut p = self.at.lock().unwrap();
            let (g, at) = p.get(&to)?.clone();
            let mut f = File::open(&self.files[0]).ok()?;
            let meta = f.metadata().ok()?;
            if gen(&meta) != g || at >= meta.len() || meta.len() - at > CHUNK { return None; }
            let b = part(&mut f, at, meta.len() - at).ok()?;
            let d = hex(&self.seal(0, &g, at, &b).ok()?);
            p.insert(to, (g.clone(), at + b.len() as u64));
            let s = self.key.sign(pushed(net, to, &g, at, count, &d).as_bytes());
            Some(m.clone().with("gen", g).with("at", at.to_string()).with("data", d).with("psig", hex(&s.to_bytes())))
        };
        go().unwrap_or(m)
    }
    /// Opens a stored copy. Copy: 32 bytes of identity, then `length (4) | position (8) | nonce | ciphertext`
    fn open(&self, file: usize, copy: &Path, to: &Path) -> R<()> {
        let (mut f, mut out) = (std::io::BufReader::new(File::open(copy).map_err(|e| e.to_string())?), std::io::BufWriter::new(OpenOptions::new().write(true).create_new(true).open(to).map_err(|e| e.to_string())?));
        let mut g = [0u8; 32];
        f.read_exact(&mut g).map_err(|_| "copy is empty")?;
        let (g, mut end) = (String::from_utf8(g.into()).map_err(|_| "damaged copy")?, 0u64);
        while let Some((at, b)) = frame(&mut f) {
            if at != end { return Err("gap in the copy".into()); }
            let p = self.c.decrypt(b[..NONCE].into(), Payload { msg: &b[NONCE..], aad: &self.aad(file, &g, at) }).map_err(|_| "copy was altered or belongs to another key")?;
            out.write_all(&p).map_err(|e| e.to_string())?;
            end += p.len() as u64;
        }
        out.into_inner().map_err(|e| e.to_string())?.sync_all().map_err(|e| e.to_string())
    }
}
/// The next complete piece; an unfinished last write is dropped.
fn frame(f: &mut impl Read) -> Option<(u64, Vec<u8>)> {
    let mut h = [0u8; 12];
    f.read_exact(&mut h).ok()?;
    let n = u32::from_be_bytes(h[..4].try_into().unwrap()) as usize;
    if n <= NONCE + TAG || n > NONCE + TAG + CHUNK as usize { return None; }
    let mut b = vec![0; n];
    f.read_exact(&mut b).ok()?;
    Some((u64::from_be_bytes(h[4..].try_into().unwrap()), b))
}

/// A copy of one file of another relay
struct Held { path: PathBuf, f: Option<File>, gen: String, /** position in the plaintext */ at: u64, len: u64, /** copy restarted under a new identity; replaces the old one when complete */ fresh: bool }
impl Held {
    fn open(path: PathBuf) -> std::io::Result<Held> {
        let mut h = Held { path, f: None, gen: String::new(), at: 0, len: 0, fresh: false };
        let Ok(f) = File::open(&h.path) else { return Ok(h) };
        let (mut f, mut g) = (std::io::BufReader::new(f), [0u8; 32]);
        if f.read_exact(&mut g).is_err() { return Ok(h); }
        h.len = 32;
        while let Some((at, b)) = frame(&mut f) { if at != h.at { break; } h.at += (b.len() - NONCE - TAG) as u64; h.len += 12 + b.len() as u64; }
        h.gen = String::from_utf8_lossy(&g).into();
        let f = OpenOptions::new().append(true).open(&h.path)?;
        f.set_len(h.len)?;
        h.f = Some(f);
        Ok(h)
    }
    /// Requests the next pieces without waiting for answers. Returns the number in the last answer if the file is finished. On an unexpected answer (file renewed) the rest is dropped:
    /// a request past the end is answered from the start, and that answer must not reset the copy.
    fn ahead(&mut self, link: &mut Option<Link>, ask: &impl Fn(u64, &str) -> Msg) -> R<Option<u64>> {
        let Some(mut l) = link.take() else { return Ok(None) };
        let (from, g) = (self.at, self.gen.clone());
        for n in 0..AHEAD { if l.say(&ask(from + n * CHUNK, &g)).is_err() { return Ok(None); } }
        let (mut end, mut on) = (None, true);
        for _ in 0..AHEAD {
            let Ok(a) = l.hear() else { return Ok(end) };
            if a.head != "200 OK" { return Ok(end); } // the other side closes the connection too
            on = on && end.is_none() && a.get("gen") == Ok(&g[..]) && num::<u64>(&a, "at") == Ok(self.at);
            if on && !self.put(&a)? { end = Some(num(&a, "count")?); }
        }
        *link = Some(l);
        Ok(end)
    }
    fn none() -> Held { Held { path: PathBuf::new(), f: None, gen: String::new(), at: 0, len: 0, fresh: false } }
    /// Pulls to the end of the file. Returns the number in the last answer, and whether the owner is preparing a new file. `once`: a single round. `soon`: the early copy of that file.
    fn pull(&mut self, link: &mut Option<Link>, dial: impl Fn() -> Option<Link>, ask: impl Fn(u64, &str) -> Msg, soon: &mut Held, once: bool) -> R<(u64, bool)> {
        loop {
            let m = ask(self.at, if self.f.is_some() { &self.gen } else { "-" });
            let go = |mut l: Link| { l.say(&m).ok()?; let a = l.hear().ok()?; Some((l, a)) };
            let (l, a) = link.take().and_then(go).or_else(|| go(dial()?)).ok_or("")?;
            if a.head != "200 OK" { return Err(String::new()); } // relay is down, old or silent: keep the copy we have
            *link = Some(l);
            if soon.f.is_some() && !soon.fresh && a.get("gen")? != self.gen && a.get("gen")? == soon.gen {
                // the prepared file took over: its copy does too, and only what was added later is requested
                std::fs::rename(&soon.path, &self.path).and_then(|_| crate::relay::sync_dir(&self.path)).map_err(|e| e.to_string())?;
                let n = std::mem::replace(soon, Held { path: soon.path.clone(), ..Held::none() });
                *self = Held { path: self.path.clone(), ..n };
                continue;
            }
            let next = a.get("next").is_ok();
            if !self.put(&a)? { return Ok((num(&a, "count")?, next)); }
            if let Some(c) = self.ahead(link, &ask)? { return Ok((c, next)); }
            if once { return Ok((num(&a, "count")?, next)); }
        }
    }
    fn side(&self) -> PathBuf { let mut p = self.path.clone().into_os_string(); p.push(".new"); p.into() }
    /// Appends the answer; true if there are more pieces
    fn put(&mut self, a: &Msg) -> R<bool> {
        let e = |e: std::io::Error| e.to_string();
        let (g, at, more) = (a.get("gen")?, num::<u64>(a, "at")?, a.get("more").is_ok());
        if g.len() != 32 || !g.bytes().all(|c| c.is_ascii_hexdigit()) { return Err("damaged identity".into()); }
        if self.f.is_none() || g != self.gen || at != self.at {
            if at != 0 { return Err("position does not match".into()); }
            let mut f = File::create(self.side()).map_err(e)?;
            f.write_all(g.as_bytes()).map_err(e)?;
            (self.f, self.gen, self.at, self.len, self.fresh) = (Some(f), g.into(), 0, 32, true);
        }
        let f = self.f.as_mut().unwrap();
        if let Ok(d) = a.get("data") {
            let b = unhex(d).filter(|b| b.len() > NONCE + TAG && b.len() <= NONCE + TAG + CHUNK as usize).ok_or("damaged piece")?;
            if self.len + 12 + b.len() as u64 > MOST { return Err("copy limit reached".into()); }
            let r = f.write_all(&[&(b.len() as u32).to_be_bytes()[..], &at.to_be_bytes(), &b].concat());
            if let Err(x) = r { self.f = None; return Err(x.to_string()); } // its end is uncertain: fetched from scratch
            self.at += (b.len() - NONCE - TAG) as u64;
            self.len += 12 + b.len() as u64;
        }
        if !more {
            if a.get("data").is_ok() || self.fresh { if let Err(x) = f.sync_data() { self.f = None; return Err(x.to_string()); } }
            if self.fresh { std::fs::rename(self.side(), &self.path).and_then(|_| crate::relay::sync_dir(&self.path)).map_err(e)?; self.fresh = false; }
        }
        Ok(more)
    }
}
#[derive(Default)]
struct Got { want: HashMap<usize, u64>, have: HashMap<usize, u64>, /** piece that came with the number, signature checked */ sent: HashMap<usize, Msg> }
/// A relay keeping copies of the others
pub struct Copies { dir: PathBuf, got: Mutex<Got>, cv: Condvar }
fn held(log: &Path, of: usize, file: usize) -> PathBuf { let mut p = log.as_os_str().to_owned(); p.push(format!(".copy{of}.{file}")); p.into() }
impl Copies {
    /// Pulls the `files` of every other relay once a second, and at once when its number is awaited.
    pub fn start(net: Arc<Network>, i: usize, key: SigningKey, log: &Path, files: usize) -> Arc<Copies> { let all: Vec<_> = (0..net.p.n).collect(); Copies::of(net, i, key, log, files, &all) }
    /// Copies only those in `of`.
    pub fn of(net: Arc<Network>, i: usize, key: SigningKey, log: &Path, files: usize, of: &[usize]) -> Arc<Copies> {
        let c = Arc::new(Copies { dir: log.into(), got: Mutex::default(), cv: Condvar::new() });
        for j in of.iter().copied().filter(|j| *j != i) {
            let (me, net, key) = (c.clone(), net.clone(), key.clone());
            std::thread::spawn(move || {
                let (mut link, mut last): (Option<Link>, String) = (None, String::new());
                let mut hs: Option<Vec<(Held, Held)>> = None;
                let mut asked: Option<Instant> = None;
                loop {
                    let mut busy = false;
                    let sent = me.got.lock().unwrap().sent.remove(&j);
                    let r = (|| -> R<u64> {
                        if hs.is_none() { hs = Some((0..files).map(|k| { let p = held(&me.dir, j, k); let mut q = p.clone().into_os_string(); q.push(".soon"); let _ = std::fs::remove_file(&q); Ok((Held::open(p)?, Held::open(q.into())?)) }).collect::<std::io::Result<_>>().map_err(|e| e.to_string())?); }
                        // Asks again at least once a second: only that answer announces a compaction.
                        if let (Some(a), Some((h, _)), true) = (&sent, hs.as_mut().unwrap().first_mut(), files == 1 && asked.is_some_and(|t| t.elapsed() < Duration::from_secs(1))) {
                            if h.f.is_some() && !h.fresh && a.get("gen") == Ok(&h.gen[..]) && num::<u64>(a, "at") == Ok(h.at) { h.put(a)?; return num(a, "count"); }
                        }
                        asked = Some(Instant::now());
                        let mut count = u64::MAX;
                        for (k, (h, soon)) in hs.as_mut().unwrap().iter_mut().enumerate() {
                            let ask = |early: bool, at: u64, g: &str| { let m = ask("LOG", &net, &key, i, j, k, at).with("gen", g); if early { m.with("next", "1") } else { m } };
                            let (c, next) = h.pull(&mut link, || net.link(j).ok(), |at, g| ask(false, at, g), soon, false)?;
                            count = count.min(c);
                            // The replacement file is fetched piece by piece, returning to the live log in between so that acknowledging new records does not wait.
                            // At the end an empty answer arrives, which tells the owner that we are done.
                            if next {
                                let was = (soon.at, soon.fresh);
                                let _ = soon.pull(&mut link, || net.link(j).ok(), |at, g| ask(true, at, g), &mut Held::none(), true);
                                busy |= was != (soon.at, soon.fresh);
                            }
                        }
                        Ok(count)
                    })();
                    let mut g = me.got.lock().unwrap();
                    match r {
                        Ok(c) => { g.have.insert(j, c); me.cv.notify_all(); }
                        Err(e) => { if !e.is_empty() && e != last { eprintln!("cannot copy relay {j}: {e}"); } last = e; drop(me.cv.wait_timeout(g, Duration::from_millis(200)).unwrap()); g = me.got.lock().unwrap(); }
                    }
                    if busy { continue; }
                    drop(me.cv.wait_timeout_while(g, Duration::from_secs(1), |g| !g.sent.contains_key(&j) && g.want.get(&j).copied().unwrap_or(0) <= g.have.get(&j).copied().unwrap_or(0)).unwrap());
                }
            });
        }
        c
    }
    /// The piece `from` sent along with the number; taken by the thread keeping the copy. Dropped if its signature fails.
    pub fn take(&self, net: &Network, me: usize, from: usize, m: &Msg) {
        let ok = || -> R<bool> { Ok(net.p.sig_ok(from, &pushed(&net.id, me, m.get("gen")?, num(m, "at")?, num(m, "count")?, m.get("data")?), m.get("psig")?)) };
        if !ok().unwrap_or(false) { return; }
        let a = Msg::new("200 OK").with("gen", m.get("gen").unwrap()).with("at", m.get("at").unwrap()).with("count", m.get("count").unwrap()).with("data", m.get("data").unwrap());
        let mut g = self.got.lock().unwrap();
        if num::<u64>(&a, "count").unwrap_or(0) <= g.have.get(&from).copied().unwrap_or(0) { return; } // an old message is being replayed
        g.sent.insert(from, a);
        self.cv.notify_all();
    }
    /// Waits until the copy of `of` contains record number `count`.
    pub fn until(&self, of: usize, count: u64, most: Duration) -> bool {
        let mut g = self.got.lock().unwrap();
        let w = g.want.entry(of).or_default();
        if count > *w { *w = count; self.cv.notify_all(); }
        !self.cv.wait_timeout_while(g, most, |g| g.have.get(&of).map_or(true, |h| *h < count)).unwrap().1.timed_out()
    }
}
/// `COPY`: a piece of the stored copy, only for its owner. Reading it does not require that the relay can vote.
pub fn give(net: &Network, me: usize, log: &Path, m: &Msg) -> R<Msg> {
    let (from, file, at) = asked("COPY", net, me, m)?;
    let mut f = File::open(held(log, from, file)).map_err(|_| "404 NO_COPY")?;
    let id = gen(&f.metadata().map_err(|_| "500 STORAGE")?);
    let b = part(&mut f, at, CHUNK).map_err(|_| "500 STORAGE")?;
    let a = Msg::new("200 OK").with("id", id);
    Ok(if b.is_empty() { a } else { a.with("data", hex(&b)) })
}

/// Rebuilds a lost log from the copies at the others; picks the most advanced valid copy of each file. Returns, per file, (relay the copy came from, number of the last record).
/// Whether the copy is advanced enough is not decided here: at startup the relay asks the others and stays silent if it is behind.
pub fn restore(net: &Network, key: &SigningKey, files: &[PathBuf]) -> R<Vec<(usize, u64)>> {
    let i = net.p.keys.iter().position(|k| *k == key.verifying_key()).ok_or("this key is not in the network file")?;
    for f in files { if f.exists() { return Err(format!("{} exists and is not overwritten. Move it elsewhere first", f.display())); } }
    let own = Owner::new(&net.id, key, files.to_vec());
    struct Tmp(Vec<PathBuf>);
    impl Drop for Tmp { fn drop(&mut self) { for f in &self.0 { let _ = std::fs::remove_file(f); } } }
    let (mut tmp, mut best) = (Tmp(vec![]), vec![]);
    for (k, f) in files.iter().enumerate() {
        let (mut top, mut why): (Option<(usize, u64, PathBuf)>, Vec<String>) = (None, vec![]);
        for j in (0..net.p.n).filter(|j| *j != i) {
            let name = |x: &str| { let mut p = f.clone().into_os_string(); p.push(format!(".{x}{j}")); PathBuf::from(p) };
            let (raw, plain) = (name("resync"), name("live"));
            for p in [&raw, &plain] { let _ = std::fs::remove_file(p); tmp.0.push(p.clone()); }
            let r = fetch(net, key, i, j, k, &raw).and_then(|_| own.open(k, &raw, &plain)).and_then(|_| crate::chain::read(&plain).map_err(|e| e.to_string()));
            let _ = std::fs::remove_file(&raw);
            match r { Ok(c) if top.as_ref().map_or(true, |t| c.chain.n > t.1) => top = Some((j, c.chain.n, plain)), Ok(_) => {} Err(e) => why.push(format!("relay {j}: {e}")) }
        }
        best.push(top.ok_or_else(|| format!("no valid copy of {}\n  {}", f.display(), why.join("\n  ")))?);
    }
    for (f, b) in files.iter().zip(&best) { std::fs::rename(&b.2, f).and_then(|_| crate::relay::sync_dir(f)).map_err(|e| e.to_string())?; }
    Ok(best.into_iter().map(|b| (b.0, b.1)).collect())
}
fn fetch(net: &Network, key: &SigningKey, i: usize, j: usize, k: usize, to: &Path) -> R<()> {
    let (mut link, mut out, mut at, mut id) = (net.link(j)?, File::create(to).map_err(|e| e.to_string())?, 0u64, None);
    // an empty piece is the end of the file; a relay without a copy shows on the first request
    let mut step = 1;
    loop {
        for n in 0..step { link.say(&ask("COPY", net, key, i, j, k, at + n * CHUNK)).map_err(|e| e.to_string())?; }
        for _ in 0..step {
            let a = link.hear().map_err(|e| e.to_string())?;
            if a.head != "200 OK" { return Err(a.head); }
            let b = unhex(a.get("data").unwrap_or("")).ok_or("damaged piece")?;
            if id.get_or_insert(a.get("id")?.to_string()) != a.get("id")? { return Err("the copy was renewed while being read; try again".into()); }
            out.write_all(&b).map_err(|e| e.to_string())?;
            at += b.len() as u64;
            if (b.len() as u64) < CHUNK { return Ok(()); }
            if at > MOST { return Err("copy too large".into()); }
        }
        step = AHEAD;
    }
}
/// Files a relay must not lose; a voting relay also has the ballot box.
pub fn files(log: &Path, votes: bool) -> Vec<PathBuf> { let mut v = log.as_os_str().to_owned(); v.push(".votes"); if votes { vec![log.into(), v.into()] } else { vec![log.into()] } }
