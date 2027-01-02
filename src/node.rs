//! The relay network running as separate processes, and the jobs opened on it (`zkp relay`, `job`, `join`, `tally`).
//!
//! The network file is the same for everyone: `zkp-net-v1 f q start-day`, then `public-key@server:port` per line and optionally `opener public-key`.
//! These relays accept only `RUN`: the setup of the payment circuits has a fixed seed, so they are disabled here.
use crate::{ballot::{self, Ballots, Permit}, client::{Fail, Net}, gate::effort, door::{Door, Limits, State}, lang::{self, Lang, Note, Sent}, link::Link, list::List, relay::*, run, seal::{self, Deal, Group, Secret}, setup::Setup, tally, web::{today, Card}, wire::*, witness::{self, Desk, Witness}, copy, zk};
use ark_bn254::Fr;
use ed25519_dalek::{Signer, SigningKey, VerifyingKey};
use sha2::{Digest, Sha256};
use std::{collections::{BTreeMap, HashMap}, net::{TcpListener, TcpStream, ToSocketAddrs}, path::Path, sync::{Arc, Mutex}, time::{Duration, Instant}};
type R<T> = Result<T, String>;

pub const WEEK: u64 = 7;

#[derive(Clone)]
pub struct Network { pub p: Params, pub at: Vec<String>, pub start: u64, pub id: String, /** who may open jobs; if empty, anyone may and could fill the box */ pub openers: Vec<VerifyingKey>, /** the relays' joint voting key (`NET.seal`); for sealed jobs */ pub seal: Option<Arc<(Group, Vec<Deal>)>> }
impl Network {
    pub fn text(f: usize, start: u64, relays: &[String], openers: &[String]) -> R<String> {
        let mut t = format!("zkp-net-v1 {f} {} {start}\n{}\n", 2 * f + 1, relays.join("\n"));
        for o in openers { t += &format!("opener {o}\n"); }
        Self::parse(&t).map(|_| t)
    }
    pub fn parse(t: &str) -> R<Network> {
        let (h, rest) = t.split_once('\n').ok_or("network file is empty")?;
        let [tag, f, q, start] = h.split(' ').collect::<Vec<_>>()[..] else { return Err("the first line of the network file is damaged".into()) };
        let num = |s: &str| s.parse::<u64>().map_err(|_| "the first line of the network file is damaged".to_string());
        if tag != "zkp-net-v1" { return Err("not a network file".into()); }
        let (f, q, start) = (num(f)? as usize, num(q)? as usize, num(start)?);
        let (mut keys, mut at, mut openers) = (vec![], vec![], vec![]);
        let key = |k: &str| unhex(k).and_then(|b| <[u8; 32]>::try_from(b).ok()).and_then(|b| VerifyingKey::from_bytes(&b).ok());
        for l in rest.lines() {
            if let Some(k) = l.strip_prefix("opener ") {
                let k = key(k).ok_or(format!("damaged key: {l}"))?;
                if openers.contains(&k) || openers.len() == 64 { return Err(format!("duplicate or too many openers: {l}")); }
                openers.push(k);
                continue;
            }
            let (k, a) = l.split_once('@').ok_or(format!("damaged relay line: {l}"))?;
            let k = key(k).ok_or(format!("damaged key: {l}"))?;
            // if the same key counted as two relays, one person would hold two votes
            if keys.contains(&k) || at.iter().any(|x| x == a) { return Err(format!("duplicate relay: {l}")); }
            keys.push(k);
            at.push(a.to_string());
        }
        let n = keys.len();
        if n == 0 || n > 64 || f >= 64 || n <= 3 * f || q <= 2 * f || q > n - f { return Err(format!("{n} relays cannot withstand {f} bad ones: n > 3f is required (at most 64)")); }
        Ok(Network { p: Params { n, f, q, cap: 1 << zk::DEPTH, fee: 4, seals: None, tokens: vec![], keys, genesis: HashMap::new() }, at, start, id: hex(&Sha256::digest(t)), openers, seal: None })
    }
    /// Builds the joint key from the relays' deals; all deals and their signatures are checked.
    pub fn sealed(mut self, deals: &str) -> R<Network> { self.seal = Some(Arc::new(Group::read(&self.id, &self.p.keys, self.p.strong(), deals)?)); Ok(self) }
    /// Deal of relay `i`; the opening threshold is `n-f`.
    pub fn deal(&self, key: &SigningKey) -> R<Deal> { let i = self.p.keys.iter().position(|k| *k == key.verifying_key()).ok_or("this key is not in the network file")?; Ok(Deal::new(&self.id, &self.p.keys, self.p.strong(), i, key)) }
    /// The current week in the network's calendar
    pub fn week(&self) -> u64 { today().saturating_sub(self.start) / WEEK }
    /// Days since the network started
    pub fn day(&self) -> u64 { today().saturating_sub(self.start) }
    fn tcp(&self, i: usize, wait: u64) -> Option<TcpStream> {
        let a = self.at.get(i)?.to_socket_addrs().ok()?.next()?;
        let s = TcpStream::connect_timeout(&a, Duration::from_secs(3)).ok()?;
        s.set_read_timeout(Some(Duration::from_secs(wait))).ok()?;
        s.set_write_timeout(Some(Duration::from_secs(wait))).ok()?;
        Some(s)
    }
    pub fn link(&self, i: usize) -> R<Link> { Link::dial(Box::new(self.tcp(i, 20).ok_or(GONE)?), &self.id, &self.p.keys[i]).map_err(|e| e.to_string()) }
}
/// The relay cannot be reached: not retried.
const GONE: &str = "unreachable";
/// A crowded relay may drop a connection it sees as idle; requests are repeatable, so they are tried a few times.
fn retry<T>(mut f: impl FnMut() -> R<T>) -> Option<T> {
    for k in 1..=6 { match f() { Ok(x) => return Some(x), Err(e) if e == GONE => return None, Err(_) => std::thread::sleep(Duration::from_millis(50 * k)) } }
    None
}
fn ask(mut l: Link, m: &Msg) -> R<Msg> { l.say(m).and_then(|_| l.hear()).map_err(|e| e.to_string()) }
/// A direct connection: encrypted, but every relay sees the client's network address together with the request.
impl Net for Network { fn call(&self, i: usize, m: &Msg) -> Option<Msg> { retry(|| ask(self.link(i)?, m)) } }
/// To all relays through a single entry. The entry sees the network address but not the request; the others see the request but not the address.
/// The request itself is never put to the entry: its approval is missing.
pub struct Hidden<'a> { net: &'a Network, pub entry: usize }
impl<'a> Hidden<'a> {
    /// The entry is chosen from the person's secret and does not change: choosing another on every try would sooner or later hit a malicious one.
    pub fn new(net: &'a Network, sk: Fr) -> R<Self> { Self::among(net, sk, net.p.all()) }
    /// Chooses the entry only from `who`.
    pub fn among(net: &'a Network, sk: Fr, who: u64) -> R<Self> {
        let mut o: Vec<_> = (0..net.p.n).filter(|i| who >> i & 1 == 1).collect();
        o.sort_by_cached_key(|i| Sha256::digest(format!("zkp-entry-v1|{}|{}|{i}", net.id, fr(sk))));
        let entry = o.into_iter().find(|i| retry(|| net.link(*i)).is_some()).ok_or("not enough relays reachable")?;
        Ok(Hidden { net, entry })
    }
}
impl Hidden<'_> {
    /// connection to `i` through the entry
    pub fn path(&self, i: usize) -> R<Link> {
        if i == self.entry { return Err(GONE.into()); }
        let mut l = self.net.link(self.entry)?;
        l.say(&Msg::new(&format!("VIA {i}"))).map_err(|e| e.to_string())?;
        match &l.hear().map_err(|e| e.to_string())?.head[..] { "200 OK" => {} "502 NO_ROUTE" => return Err(GONE.into()), x => return Err(x.into()) }
        Link::dial(Box::new(l), &self.net.id, &self.net.p.keys[i]).map_err(|e| e.to_string())
    }
}
impl Net for Hidden<'_> { fn call(&self, i: usize, m: &Msg) -> Option<Msg> { retry(|| ask(self.path(i)?, m)) } }
/// Connections opened in advance. On a new connection a request takes three round trips (TCP, handshake, request), and longer through the entry; on a ready one, one.
/// Each connection carries a single request: sending two requests over one connection would link them in the relay's eyes.
/// The price: the relay sees how early the request was prepared, and may drop an idle connection; then a new one is opened.
pub struct Warm<'a> { dial: Box<dyn Fn(usize) -> R<Link> + Send + Sync + 'a>, ready: Vec<Mutex<Option<(R<Link>, Instant)>>>, /** connections older than this are not used; a relay gives a conversation 60 s */ pub age: Duration }
impl<'a> Warm<'a> {
    pub fn new(n: usize, dial: impl Fn(usize) -> R<Link> + Send + Sync + 'a) -> Self { Warm { dial: Box::new(dial), ready: (0..n).map(|_| Mutex::new(None)).collect(), age: Duration::from_secs(40) } }
    /// Connects to the given relays at once and returns when all have settled. Should be called while the proof is being computed.
    pub fn warm(&self, to: &[usize]) { std::thread::scope(|s| for &i in to { s.spawn(move || { let l = (self.dial)(i); *self.ready[i].lock().unwrap() = Some((l, Instant::now())); }); }) }
}
impl Net for Warm<'_> {
    fn call(&self, i: usize, m: &Msg) -> Option<Msg> {
        let kept = self.ready[i].lock().unwrap().take().filter(|x| x.1.elapsed() < self.age);
        match kept {
            Some((Ok(l), _)) => if let Ok(a) = ask(l, m) { return Some(a); }, // if it was dropped a new one is opened; requests are repeatable
            Some((Err(e), _)) if e == GONE => return None, // unreachable just now
            _ => {}
        }
        retry(|| ask((self.dial)(i)?, m))
    }
}
/// The relay's job as an entry: if the request is `VIA t`, carries the conversation to `t`. Returns whether it was such a request.
pub(crate) fn via(net: &Network, i: usize, pass: &crate::door::Pass, c: &mut Link, m: &Msg) -> bool {
    let Some(to) = m.head.strip_prefix("VIA ") else { return false };
    // carried only to relays of the network; a relay is not an open proxy
    let to = to.parse().ok().filter(|t| *t != i && *t < net.p.n);
    let Some(t) = to.and_then(|t| net.tcp(t, 20)) else { let _ = c.say(&Msg::new("502 NO_ROUTE")); return true };
    let Some(mut t) = pass.carry(t) else { let _ = c.say(&Msg::new("503 FULL")); return true };
    if c.say(&Msg::new("200 OK")).is_ok() { let _ = c.carry(&mut t, &|w| { pass.state(if w { State::Routed } else { State::Idle }); }); }
    true
}
/// Runs a relay. `log` is the record of its votes; if deleted the relay forgets its old votes, and it goes silent if the other relays show this (`witness.rs`).
pub fn relay(net: Network, key: SigningKey, log: &Path, l: TcpListener) -> R<()> { relay_with(net, key, log, l, Limits::default()) }
pub fn relay_with(net: Network, key: SigningKey, log: &Path, l: TcpListener, lim: Limits) -> R<()> {
    let i = net.p.keys.iter().position(|k| *k == key.verifying_key()).ok_or("this key is not in the network file")?;
    let me = Arc::new(net.seal.as_ref().map(|s| Secret::new(&net.id, i, &key, &s.1)).transpose()?);
    let (net, key) = (Arc::new(net), Arc::new(key));
    // there are no payments in this network and no fee is asked; the openers' shares protect the space
    let r = Arc::new(Mutex::new(Relay::open_with(i, (*key).clone(), net.p.clone(), log, usize::MAX).map_err(|e| e.to_string())?));
    // signed results, to be given to the counter once the job closes: `<log>.votes`
    let mut votes = Ballots::open(Path::new(&format!("{}.votes", log.display())), net.week(), net.openers.len())?;
    votes.share = lim.room / net.openers.len().max(1);
    let votes = Arc::new(votes);
    let tips = votes.clone();
    let eye = Witness::start(net.clone(), i, (*key).clone(), r.clone(), log, move || tips.tip())?;
    if lim.strict { eye.strict(); }
    let desk = Arc::new(Desk::new(eye.clone(), log, copy::files(log, true), lim.copies));
    let (clock, cal, box2, ready, own) = (r.clone(), net.clone(), votes.clone(), eye.clone(), desk.clone());
    std::thread::spawn(move || loop {
        if !ready.wait(Duration::from_secs(1)) { std::thread::sleep(Duration::from_secs(1)); continue; } // a silenced relay does not write to its logs
        let (was, now) = (clock.lock().unwrap().epoch(), cal.week());
        if now > was {
            clock.lock().unwrap().advance(now);
            if let Err(e) = Relay::tidy_with(&clock, |p| own.own.prepare(0, p, copy::PATIENCE)) { eprintln!("could not compact the log: {e}"); }
            if let Err(e) = box2.prune_with(now, |p| own.own.prepare(1, p, copy::PATIENCE)) { eprintln!("could not compact the box: {e}"); }
        }
        std::thread::sleep(Duration::from_secs(600));
    });
    let door = Door::new(lim);
    for s in l.incoming() {
        // if descriptors ran out (EMFILE), do not burn the CPU by spinning: make room
        let Ok(s) = s else { door.relieve(); std::thread::sleep(Duration::from_millis(10)); continue };
        let Some(pass) = door.enter(s) else { continue };
        let (r, net, key, votes, me, eye, desk) = (r.clone(), net.clone(), key.clone(), votes.clone(), me.clone(), eye.clone(), desk.clone());
        std::thread::spawn(move || {
            let Ok(mut c) = Link::accept(Box::new(pass.s.clone()), &net.id, &key) else { return };
            let Ok(m) = c.hear() else { return };
            if via(&net, i, &pass, &mut c, &m) { return; }
            pass.state(State::Working);
            let verb = m.head.split(' ').next().unwrap_or("");
            if desk.serve(&mut c, &m, &pass) { return; }
            let quiet = if eye.wait(Duration::from_secs(10)) { None } else { r.lock().unwrap().mute }; // the box goes silent too: it might sign a second set in a count
            let mut a = match verb {
                _ if quiet.is_some() => Err(quiet.unwrap().to_string()),
                "RUN" => vote(&r, &votes, &net, &m),
                "RESULTS" => votes.page(&m, net.week(), net.day()),
                "EXTRA" => votes.extra(&net, &m, net.day()),
                "STATE" => votes.state(&m, net.week()),
                "PREP" | "LOCK" | "OPEN" => votes.agree(&net, (*me).as_ref(), &key, &m, net.day()),
                "LINE" => attest(&net, &key, &m, &mut c),
                _ => Err("405 ONLY_RUN".into()),
            }.unwrap_or_else(|e| Msg::new(&e));
            if a.head.starts_with("200") && !eye.hold(Duration::from_secs(5)) { a = Msg::new(witness::UNSEEN); }
            pass.state(State::Idle);
            let _ = c.say(&a);
        });
    }
    Ok(())
}

/// Signs the result and puts it in the box. Programs without a mark cannot be counted and do not enter the box.
fn vote(r: &Mutex<Relay>, votes: &Ballots, net: &Network, m: &Msg) -> R<Msg> {
    let c = run::Claimed::parse(m, m.head.strip_prefix("RUN zkp://net/").ok_or("400 BAD_HEAD")?.into())?;
    // the permit is checked before the proof: a job that was not opened costs the relay neither space nor verification
    let p = if net.openers.is_empty() { None } else { Some(m.get("permit").ok().and_then(Permit::parse).filter(|p| p.ok(net, &c)).ok_or("403 NO_PERMIT")?) };
    if c.nul.is_empty() { return Ok(Relay::serve(r, m)); }
    let known = votes.has(&c);
    // in a sealed job the closed box is frozen: a vote arriving later must not make the counted set incomplete
    let k = p.as_ref().map_or(0, |p| p.seal);
    if !known && net.week() > c.until && (k > 0 || !ballot::in_time(&net.p, &c, m)) { return Err("410 CLOSED".into()); }
    if !known { votes.room(&c, p.as_ref())?; }
    if !known { let need = votes.toll(); if effort(m) < need { return Err(format!("503 BUSY {need}")); } }
    let proof = if k > 0 { m.get("seal")? } else if c.once.is_empty() { "-" } else { m.get("own")? };
    if k > 0 && !known {
        if net.seal.is_none() { return Err("405 NO_SEAL_KEY".into()); }
        if tally::sealed(net, k, &c, proof).is_none() { return Err("403 BAD_SEAL".into()); }
    }
    let a = Relay::serve(r, m);
    if let Ok(sig) = a.get("sig") { votes.add(&c, m.get("vk")?, m.get("proof")?, sig, proof, p.as_ref(), net.day()).map_err(|e| { eprintln!("could not write to the box: {e}"); "500 STORAGE".to_string() })?; }
    Ok(a)
}
/// Most bytes a relay loads for one history check, and the number of checks it runs at once
const LINE_MAX: usize = 8 << 20;
static LINES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
/// A relay checks a job with its history from scratch, like someone who `join`s, and signs if it holds. It stores nothing.
/// The previous job either spends no notes or its history is approved too: the check does not grow with the chain.
fn attest(net: &Network, key: &SigningKey, m: &Msg, c: &mut Link) -> R<Msg> {
    use std::sync::atomic::Ordering::SeqCst;
    let head = run::Claimed { program: m.head.strip_prefix("LINE zkp://net/").ok_or("400 BAD_HEAD")?.into(), until: num(m, "until")?, nul: vec![], data: m.frs("data")?, once: vec![] };
    // before the files: only a job that was really opened can occupy the relay
    if !net.openers.is_empty() && !m.get("permit").ok().and_then(Permit::parse).is_some_and(|p| p.head == head.data.len() && p.ok(net, &head)) { return Err("403 NO_PERMIT".into()); }
    struct Slot;
    impl Drop for Slot { fn drop(&mut self) { LINES.fetch_sub(1, SeqCst); } }
    let (_slot, had) = (Slot, LINES.fetch_add(1, SeqCst));
    if had >= 4 { return Err("503 FULL".into()); }
    c.say(&Msg::new("200 OK")).map_err(|_| "400 GONE")?;
    let (mut files, mut size) = (HashMap::<String, Vec<u8>>::new(), 0);
    loop {
        let p = c.hear().map_err(|_| "400 BAD_PART")?;
        if p.head == "END" { break; }
        let b = unhex(p.get("b")?).ok_or("400 BAD b")?;
        size += b.len() + 64;
        if p.head != "PART" || size > LINE_MAX { return Err("413 TOO_LONG".into()); }
        files.entry(p.get("name")?.into()).or_default().extend(b);
    }
    let j = Job::load_at(net, &|n| files.get(n).cloned().ok_or(format!("{n} is missing")), None, "", 0).map_err(|_| "403 BAD_JOB")?;
    if j.from.as_ref().is_some_and(|f| f.0.from.is_some()) { return Err("412 LINE_FIRST".into()); }
    if j.keys.len() > 64 { return Err("413 TOO_LONG".into()); }
    if run::id(&j.vk) != head.program || j.until != head.until || j.head() != head.data { return Err("403 BAD_JOB".into()); }
    Ok(Msg::new("200 ACK").with("sig", hex(&key.sign(j.line(net).as_bytes()).to_bytes())))
}
/// Has `n-f` relays check the job's history; returns the content of `line.txt`.
fn certify(net: &Network, dir: &Path, j: &Job) -> R<String> {
    // an old chain without approval: its history is approved first
    let older = j.from.as_ref().filter(|f| f.0.from.is_some()).map(|f| certify(net, &dir.join("from"), &f.0)).transpose()?;
    let mut parts = vec![];
    for n in ["job.txt", "program.zk", "list.txt", "notes.txt", "from/job.txt", "from/program.zk", "from/list.txt", "from/line.txt"] {
        let b = match &older { Some(t) if n == "from/line.txt" => t.clone().into_bytes(), _ => match std::fs::read(dir.join(n)) { Ok(b) => b, Err(_) => continue } };
        parts.extend(b.chunks(24 << 10).map(|b| Msg::new("PART").with("name", n).with("b", hex(b))));
    }
    let first = Msg::new(&format!("LINE zkp://net/{}", run::id(&j.vk))).with("until", j.until.to_string()).with("data", frs(&j.head())).with("permit", j.permit.as_ref().map_or("-".into(), Permit::text));
    let one = &|i: usize| -> R<String> {
        let mut l = net.link(i)?;
        let e = |e: std::io::Error| e.to_string();
        l.say(&first).map_err(e)?;
        let r = l.hear().map_err(e)?;
        if r.head != "200 OK" { return Err(r.head); }
        for p in &parts { l.say(p).map_err(e)?; }
        l.say(&Msg::new("END")).map_err(e)?;
        let r = l.hear().map_err(e)?;
        r.get("sig").ok().filter(|s| net.p.sig_ok(i, &j.line(net), s)).map(String::from).ok_or(r.head.clone())
    };
    let got: Vec<_> = std::thread::scope(|s| { let h: Vec<_> = (0..net.p.n).map(|i| s.spawn(move || { let mut r = one(i); for k in 1..4 { if r.as_ref().map_or_else(|e| e.starts_with('4') || e == GONE, |_| true) { break; } std::thread::sleep(Duration::from_millis(500 * k)); r = one(i); } r })).collect(); h.into_iter().map(|h| h.join().unwrap()).collect() });
    let sigs: Vec<_> = got.iter().enumerate().filter_map(|(i, g)| g.as_ref().ok().map(|s| format!("{i}={s}"))).collect();
    if sigs.len() < net.p.strong() { return Err(got.iter().enumerate().filter_map(|(i, g)| g.as_ref().err().map(|e| format!("relay {i}: {e}"))).collect::<Vec<_>>().join("; ")); }
    Ok(Msg::new("LINE zkp-line-v1").with("id", &j.id).with("root", fr(j.root)).with("exp", j.exp.map_or("-".into(), |e| e.to_string())).with("keys", j.keys.join(",")).with("cert", sigs.join(",")).encode())
}
/// Puts the previous job in the new job's folder. If it spends notes itself, the relays' approval is carried instead of its history; if there is no approval, the whole history (at most `CHAIN` jobs).
fn carry(net: &Network, d: &Path, a: &Job, to: &Path) -> R<()> {
    if a.from.is_none() { return copy(d, to, 0); }
    match certify(net, d, a) {
        Ok(t) => {
            std::fs::create_dir(to).map_err(|e| format!("{}: {e}", to.display()))?;
            // the key is only used to check the transcript
            let files: &[&str] = if d.join("setup.txt").exists() { &["job.txt", "program.zk", "setup.txt", "powers.bin", "key.pk"] } else { &["job.txt", "program.zk"] };
            for n in files { if d.join(n).exists() { std::fs::copy(d.join(n), to.join(n)).map_err(|e| format!("{}: {e}", d.join(n).display()))?; } }
            std::fs::write(to.join("line.txt"), t).map_err(|e| e.to_string())
        }
        Err(e) => copy(d, to, 0).map_err(|c| format!("{c}; the relays did not approve the history: {e}")),
    }
}
/// A job opened on the network: program, verification key, closing week, name, public values and the list as of that day.
/// The scope is the hash of all of it: no field can be changed while staying the same, and one person's marks in two jobs cannot be linked.
#[derive(Clone)]
pub struct Job { pub l: Lang, pub vk: Vec<u8>, pub until: u64, pub name: String, pub public: Vec<Fr>, pub list: Option<List>, pub id: String, root: Fr, /** those who built the key together, from the checked transcript; otherwise the opener built it alone */ pub makers: Option<Vec<String>>, /** the opener's permit, if the network requires it */ pub permit: Option<Permit>, /** for `take`: the closed job the notes came from, and the leaves in its relay-signed results */ pub from: Option<(Box<Job>, Vec<Fr>)>, /** results are also given while the job runs, day by day */ pub live: bool, /** last week of the notes spent in a `take` job */ exp: Option<u64>, /** keys (hashes) of the earlier jobs in the chain, sorted */ keys: Vec<String>, quorum: usize }
impl Job {
    fn new(net: &Network, l: Lang, vk: Vec<u8>, until: u64, name: String, public: Vec<Fr>, list: Option<List>, from: Option<(Box<Job>, Vec<Fr>)>, live: bool) -> R<Job> {
        if l.turns > 0 { return Err("times is used only on pages: in a job everyone is counted once".into()); }
        if l.unbanned { return Err("unbanned is used only on pages: a job has no ban list".into()); }
        // a sealed count needs a box whose set freezes at closing
        if live && l.tally.is_some() { return Err(LIVE_TALLY.into()); }
        let group = match l.tally { Some((_, k)) => fr(seal::key_id(&net.seal.as_ref().ok_or(tally::NO_KEY)?.0.keys(k))), None => String::new() };
        if l.takes.is_empty() == from.is_some() { return Err(if l.takes.is_empty() { "the program uses no notes (no take)" } else { "the program needs notes: give the job they came from (--from)" }.into()); }
        if (l.list && l.takes.is_empty()) != list.is_some() { return Err(if l.list { "the program asks for a list" } else { "the program uses no list" }.into()); }
        if l.publics.len() != public.len() { return Err("wrong number of public values".into()); }
        if name.chars().any(char::is_control) || name.len() > 200 { return Err("name is damaged or too long".into()); }
        if until >= zk::EPOCHS { return Err(format!("impossible closing week: {until}")); } // it comes with the job folder; later sums with it must not overflow
        let list_id = match &from { Some((a, v)) => format!("notes|{}|{}", a.id, frs(v)).into_bytes(), None => list.as_ref().map_or(vec![], |l| l.bytes()) };
        let mut h = Sha256::new();
        for p in [b"zkp-job-v1", net.id.as_bytes(), l.id().as_bytes(), &vk, &until.to_be_bytes(), name.as_bytes(), frs(&public).as_bytes(), &list_id] { h.update((p.len() as u64).to_be_bytes()); h.update(p); }
        if !group.is_empty() { h.update(&group); }
        if live { h.update(b"live"); }
        if from.as_ref().is_some_and(|f| until > f.0.until + lang::NOTE_LIFE) { return Err(format!("the notes expire in week {}; the job must close before that", from.unwrap().0.until + lang::NOTE_LIFE)); }
        let (mut keys, exp) = match &from { Some((a, _)) => ([&a.keys[..], &[run::id(&a.vk)]].concat(), Some(a.until + lang::NOTE_LIFE)), None => (vec![], None) };
        keys.sort();
        keys.dedup();
        let root = if l.list { zk::tree(from.as_ref().map_or_else(|| &list.as_ref().unwrap().leaves, |f| &f.1), None).0 } else { Fr::from(0u64) };
        Ok(Job { l, vk, until, name, public, list, id: hex(&h.finalize()), root, makers: None, permit: None, from, live, exp, keys, quorum: net.p.strong() })
    }
    fn ask(&self) -> Fr { if self.live { ballot::live_tag() } else { 0u64.into() } }
    /// the part of `data` fixed for the job: scope, `ask` (0 or the live-job mark), list root, public values
    fn head(&self) -> Vec<Fr> { lang::public(&self.l, self.until, &[], &[], self.scope(), self.ask(), self.root, &self.public, &[])[1..].to_vec() }
    pub fn scope(&self) -> Fr { zk::to_field(self.id.as_bytes()) }
    /// Opens a new job and writes its folder. `setup`: folder of a jointly made key; if not given the key is made here and whoever opens the job can forge proofs.
    pub fn open(net: &Network, dir: &Path, program: &str, name: &str, weeks: u64, public: &HashMap<String, Fr>, list: Option<List>, setup: Option<&Path>, opener: Option<&SigningKey>, votes: Option<u64>) -> R<Job> { Self::open_from(net, dir, program, name, weeks, public, list, setup, opener, votes, None, false) }
    /// `from`: for a program with `take`, the folder of the job that gave the notes. It must be closed or live; the results given so far are collected from the relays and put in the new job's folder.
    #[allow(clippy::too_many_arguments)]
    pub fn open_from(net: &Network, dir: &Path, program: &str, name: &str, weeks: u64, public: &HashMap<String, Fr>, list: Option<List>, setup: Option<&Path>, opener: Option<&SigningKey>, votes: Option<u64>, from: Option<&Path>, live: bool) -> R<Job> {
        let l = Lang::parse(program)?;
        if live && l.tally.is_some() { return Err(LIVE_TALLY.into()); }
        if weeks == 0 || weeks > run::MAX_AHEAD { return Err(format!("the duration must be 1-{} weeks", run::MAX_AHEAD)); }
        if let Some(n) = public.keys().find(|n| !l.publics.contains(n)) { return Err(format!("the program has no such public: {n}")); }
        let public = l.publics.iter().map(|n| public.get(n).copied().ok_or(format!("no value given for {n}"))).collect::<R<_>>()?;
        let list = if l.list && l.takes.is_empty() { list } else { None };
        let (mut from, mut docs) = (from.map(|d| Ok::<_, String>((d, Job::load(net, d)?))).transpose()?, String::new());
        let from = match from.take() {
            None => None,
            Some((d, a)) => {
                let c = ballot::count(net, &a)?;
                docs = c.docs.iter().map(|m| m.encode()).collect();
                let v = a.notes(net, &docs)?;
                Some((d, (Box::new(a), v)))
            }
        };
        let leaves = from.as_ref().map(|f| f.1.1.len() as u64);
        if !net.openers.is_empty() && !opener.is_some_and(|k| net.openers.contains(&k.verifying_key())) { return Err("on this network only the openers in the network file can open jobs; the key of one of them is needed (--opener)".into()); }
        if l.tally.is_some() && l.marks == 0 { return Err("a sealed job needs a mark".into()); }
        if l.tally.is_some() && (setup.is_none() || net.openers.is_empty()) { return Err(if setup.is_none() { SOLE } else { "a sealed job needs a network with named openers (zkp net .. --openers)" }.into()); }
        let votes = match (votes, &list) {
            (Some(0), _) => return Err("at least 1 vote is needed".into()),
            (Some(v), _) => v,
            _ if net.openers.is_empty() => 0,
            // every result spends at least one note
            _ if leaves.is_some() => leaves.unwrap(),
            // one mark per member: there cannot be more results than members, so an outsider cannot take up space
            (None, Some(m)) if l.text.lines().any(|x| x.trim() == "mark me") && l.text.lines().any(|x| x.trim().starts_with("member card(id(me),")) => m.alive() as u64,
            _ => return Err("in this program one person can produce several results: state the most results to accept with --votes".into()),
        };
        let (pk, makers) = match setup {
            None => (lang::setup(&l)?, None),
            Some(d) => { let (mut b, s) = (vec![], Setup::load(&l, d)?); ark_serialize::CanonicalSerialize::serialize_uncompressed(s.done()?, &mut b).map_err(|e| e.to_string())?; (b, Some(s.makers())) }
        };
        let vk = lang::vk(&lang::keys(&pk).ok_or("could not make the key")?);
        let mut j = Job { makers, ..Job::new(net, l, vk, net.week() + weeks, name.into(), public, list, from.as_ref().map(|f| f.1.clone()), live)? };
        if let Some(k) = opener.filter(|_| !net.openers.is_empty()) { j.permit = Some(Permit::sign(&net.id, k, &run::id(&j.vk), j.until, &j.head(), votes, j.l.tally.as_ref().map_or(0, |t| t.1))); }
        let put = |n: &str, b: &[u8]| std::fs::write(dir.join(n), b).map_err(|e| format!("{}: {e}", dir.join(n).display()));
        std::fs::create_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        put("program.zk", j.l.text.as_bytes())?;
        put("key.pk", &pk)?;
        for n in ["setup.txt", "powers.bin"] { if let Some(d) = setup { put(n, &std::fs::read(d.join(n)).map_err(|e| e.to_string())?)?; } }
        if let Some(l) = &j.list { put("list.txt", l.text().as_bytes())?; }
        if let Some((d, (a, _))) = &from { carry(net, d, a, &dir.join("from"))?; put("notes.txt", docs.as_bytes())?; }
        put("job.txt", Msg::new("JOB zkp-job-v1").with("name", name).with("until", j.until.to_string()).with("public", frs(&j.public)).with("vk", hex(&j.vk)).with("permit", j.permit.as_ref().map_or("-".into(), Permit::text)).with("live", if j.live { "1" } else { "0" }).encode().as_bytes())?;
        Ok(j)
    }
    pub fn load(net: &Network, dir: &Path) -> R<Job> { Self::load_at(net, &|n| std::fs::read(dir.join(n)).map_err(|e| format!("{}: {e}", dir.join(n).display())), Some(dir), "", 0) }
    /// `file`: the files in the job folder. Without `dir` (when a relay checks) the setup transcript is not looked at.
    fn load_at(net: &Network, file: &dyn Fn(&str) -> R<Vec<u8>>, dir: Option<&Path>, at: &str, deep: usize) -> R<Job> {
        if deep > CHAIN { return Err("job chain too long".into()); }
        let read = |n: &str| String::from_utf8(file(&format!("{at}{n}"))?).map_err(|_| format!("{n}: not text"));
        let m = Msg::parse(&read("job.txt")?).filter(|m| m.head == "JOB zkp-job-v1").ok_or("job.txt is damaged")?;
        let l = Lang::parse(&read("program.zk")?)?;
        let live = m.get("live").is_ok_and(|x| x == "1");
        // if the relays checked and signed the history of the previous job, that history is not carried
        let line = if deep > 0 { read("line.txt").ok() } else { None };
        let from = if l.takes.is_empty() || line.is_some() { None } else { let a = Job::load_at(net, file, dir.map(|d| d.join("from")).as_deref(), &format!("{at}from/"), deep + 1)?; let v = a.notes(net, &read("notes.txt")?)?; Some((Box::new(a), v)) };
        let list = if l.list && from.is_none() && line.is_none() { Some(List::parse(&read("list.txt")?).ok_or("list.txt is damaged or its signature does not match")?) } else { None };
        let (vk, until, name, public) = (unhex(m.get("vk")?).ok_or("job.txt is damaged")?, num(&m, "until")?, m.get("name")?.to_string(), m.frs("public")?);
        let mut j = match line {
            None => Job::new(net, l, vk, until, name, public, list, from, live)?,
            Some(t) => {
                let t = Msg::parse(&t).ok_or("line.txt is damaged")?;
                let exp = if l.takes.is_empty() { None } else { Some(num(&t, "exp")?) };
                let j = Job { l, vk, until, name, public, list: None, id: t.get("id")?.into(), root: t.fr("root")?, makers: None, permit: None, from: None, live, exp, keys: t.get("keys")?.split(',').filter(|k| !k.is_empty()).map(String::from).collect(), quorum: net.p.strong() };
                if !net.p.cert_ok(&j.line(net), t.get("cert")?, net.p.strong(), net.p.all()) { return Err("the relay signatures approving the previous job's history do not match".into()); }
                j
            }
        };
        j.permit = match m.get("permit") { Ok("-") | Err(_) => None, Ok(p) => Some(Permit::parse(p).ok_or("job.txt is damaged")?) };
        let c = run::Claimed { program: run::id(&j.vk), until: j.until, nul: vec![], data: j.head(), once: vec![] };
        if !net.openers.is_empty() && !j.permit.as_ref().is_some_and(|p| p.head == c.data.len() && p.ok(net, &c)) { return Err("the job has no permit, or the permit is not for this job".into()); }
        // if there is a transcript it must be right: a fake one must not silence the warning
        if let Some(d) = dir.filter(|d| d.join("setup.txt").exists()) { j.makers = Some(j.audit(d)?.makers()); }
        if dir.is_some() && j.l.tally.is_some() && j.makers.is_none() { return Err(SOLE.into()); }
        if j.permit.as_ref().map_or(0, |p| p.seal) != j.l.tally.as_ref().map_or(0, |t| t.1) { return Err("the job's permit does not match the seal".into()); }
        Ok(j)
    }
    /// The relay's signature "I checked the history of this job": with its list and the whole chain before it following the rules, the job is this.
    /// The identity is bound to all of these but cannot be recomputed without the history; so all fields that will be used are written out as well.
    fn line(&self, net: &Network) -> String {
        let sha = |b: &[u8]| hex(&Sha256::digest(b));
        format!("zkp-line-v1|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}", net.id, self.id, self.l.id(), sha(&self.vk), self.until, self.live as u8, sha(self.name.as_bytes()), frs(&self.public), fr(self.root), self.exp.map_or("-".into(), |e| e.to_string()), self.keys.join(","))
    }
    /// Keys whose joint setup transcript was checked in this folder
    fn audited(&self) -> Vec<String> { self.makers.iter().map(|_| run::id(&self.vk)).chain(self.from.iter().flat_map(|f| f.0.audited())).collect() }
    /// Checks the transcript of the joint setup from scratch and confirms that the job's key came from it.
    pub fn audit(&self, dir: &Path) -> R<Setup> {
        if !dir.join("setup.txt").exists() { return Err("whoever opened the job made the key alone: they can forge answers".into()); }
        let s = Setup::load(&self.l, dir)?;
        if s.vk()? != self.vk { return Err("the transcript is not for this job's key".into()); }
        Ok(s)
    }
    /// Notes in this job's certificates, in certificate order. The relay signatures of every certificate and its belonging to this job are checked: no made-up note enters the list.
    /// A missing certificate goes unnoticed; a person whose note is missing sees it when joining.
    fn notes(&self, net: &Network, docs: &str) -> R<Vec<Fr>> {
        if self.l.gives.is_empty() { return Err("the previous job gives no notes (no give or send)".into()); }
        let mut v = vec![];
        for d in docs.split_inclusive("\n\n") {
            let c = run::check(&net.p, &Msg::parse(d).ok_or("notes.txt is damaged")?)?;
            if !self.mine(&c) { return Err("notes.txt contains a certificate of another job".into()); }
            v.extend_from_slice(&c.data[c.data.len() - self.l.tail()..][..self.l.gives.len()]);
        }
        if v.is_empty() { return Err("the previous job has no notes".into()); }
        if v.len() > 1 << zk::DEPTH { return Err("the previous job has too many notes".into()); }
        Ok(v)
    }
    pub fn describe(&self) -> String {
        let mut o = vec![format!("job: {}", self.name)];
        o.extend(self.l.text.lines().map(|x| format!("  {x}")));
        o.extend(self.l.shown(&self.public).iter().map(|v| format!("  ({v})")));
        if let Some(l) = &self.list { o.push(format!("  ({} people in the list{})", l.alive(), if l.alive() < 50 { "; the list is short, who you are may be guessed" } else { "" })); }
        if let Some((a, v)) = &self.from { o.push(format!("  spends a note: from the job \"{}\" ({}); {} notes in the list{}", a.name, &a.id[..16], v.len(), if v.len() < 50 { "; short, who you are may be guessed" } else { "" })); if a.makers.is_none() { o.push("  WARNING: one person made the previous job's key and can make up notes".into()); }
            let (ok, last) = (self.audited(), run::id(&a.vk));
            let k = self.keys.iter().filter(|k| **k != last && !ok.contains(k)).count();
            if k > 0 { o.push(format!("  WARNING: the transcripts of {k} older keys in the chain are not here; whoever made them may have made up notes")); }
        }
        let (sends, own) = (self.l.sends(), self.l.gives.len() - self.l.sends());
        if own > 0 { o.push(format!("  gives you {own} private notes; only you see their values")); }
        if sends > 0 { o.push(format!("  sends {sends} notes to SOMEONE ELSE (to the addresses you give with --to); this cannot be undone")); }
        o.extend(self.l.told().iter().map(|t| format!("  made public: {t}")));
        if let Some((n, k)) = &self.l.tally { o.push(format!("  sealed: {n} (1-{k}); only the totals are opened. Opening a single vote takes {} relays cheating together", self.quorum)); }
        if self.live { o.push("  results are also given while the job runs: the day you answered is visible".into()); }
        if let Some(p) = &self.permit { o.push(format!("  at most {} answers are accepted", p.max)); }
        o.push(match &self.makers {
            Some(m) => format!("  the key was made jointly by (transcript checked, names not): {}", m.join(", ")),
            None => "  WARNING: whoever opened the job made the key alone and can forge answers".into(),
        });
        o.join("\n")
    }
    /// Makes the proof and has `n-f` relays approve it. Returns a certificate anyone can check. Calling again with the same answer is safe.
    /// Unless `direct`, the request goes through an entry and the entry does not approve; so `n-f` of `n-1` relays must be enough.
    pub fn join(&self, net: &Network, card: &Card, pk: &[u8], direct: bool) -> R<Msg> { self.join_with(net, card, pk, direct, &[], &[], &mut |_, _| Err("this job gives you a private note; name the file to keep it in (--keep, --sent)".into())) }
    /// `held`: the notes at hand. `to`: receivers of the `send` lines. `keep`: stores the notes given and sent, and is called **before** the answer is sent; if they cannot be stored nothing is sent.
    pub fn join_with(&self, net: &Network, card: &Card, pk: &[u8], direct: bool, held: &[Note], to: &[Fr], keep: &mut dyn FnMut(&[Note], &[Sent]) -> R<()>) -> R<Msg> {
        if card.allow.as_ref() != Some(&self.id) { return Err(format!("you have not consented to this job.\n{}\nconsent code: {}", self.describe(), self.id)); }
        if let (Some(a), Some(b)) = (&self.list, &card.list) { if a.issuer != b.issuer { return Err("the job uses the list of an issuer other than the one on your card".into()); } } else if self.list.is_some() { return Err("this job needs an issuer's list and you have none".into()); }
        let k = lang::keys(pk).ok_or("damaged proving key")?;
        if lang::vk(&k) != self.vk { return Err("the proving key is not for this job".into()); }
        let c = card.fill(self.l.clone(), &self.public, self.from.as_ref().map(|f| &f.1).or(self.list.as_ref().map(|l| &l.leaves)).map_or(&[], |v| v), held, to, self.until, self.scope(), self.ask(), net.seal.as_ref().map(|s| &s.0))?;
        if !self.l.gives.is_empty() { keep(&c.given()?, &c.sent()?)?; }
        let (marks, public) = (c.x.marks.clone(), c.public());
        let (once, data) = (c.x.once.clone(), public[1 + marks.len() + c.x.once.len()..].to_vec());
        let is = run::Claimed { program: run::id(&self.vk), until: self.until, nul: marks.clone(), data: data.clone(), once: once.clone() };
        let own = c.own(&is.stmt());
        let seal = match self.l.tally {
            None => None,
            Some((_, n)) => {
                let (keys, r) = (net.seal.as_ref().ok_or(tally::NO_KEY)?.0.keys(n), c.x.r.ok_or("could not make the seal")?);
                let s = seal::Sealed::read(&keys, &public[public.len() - seal::width(n)..]).ok_or("could not make the seal")?;
                Some(hex(&seal::attest(&is.stmt(), &keys, &s, r)))
            }
        };
        // connections open while the proof is computed
        let sk = card.sk;
        let (proof, way) = std::thread::scope(|s| {
            let way = s.spawn(move || -> R<Warm> {
                let w = if direct { Warm::new(net.p.n, |i| net.link(i)) } else { let h = Hidden::new(net, sk)?; Warm::new(net.p.n, move |i| h.path(i)) };
                w.warm(&(0..net.p.n).collect::<Vec<_>>());
                Ok(w)
            });
            (lang::prove(&k, c), way.join().unwrap())
        });
        let (proof, way) = (proof?, way?);
        let permit = self.permit.as_ref().map(Permit::text);
        let more: Vec<_> = permit.iter().map(|p| ("permit", &p[..])).chain(seal.iter().map(|s| ("seal", &s[..]))).chain((!own.is_empty()).then_some(("own", &own[..]))).collect();
        run::run_with(&way, &net.p, &self.vk, &proof, self.until, &marks, &data, &once, &more).map_err(|e| {
            let few = !direct && !e.0.iter().any(|m| m.head == "409 ALREADY_USED" || m.head == "409 NOTE_SPENT" || m.head == "410 CLOSED" || m.head == "507 JOB_FULL");
            why(e) + if few { "\nThe entry relay cannot approve, so almost all of the others must be up. Try again later or add --direct: relays then see your network address together with your answer." } else { "" }
        })
    }
    /// Is the certificate for this job? Returns (marks, outputs).
    pub fn check(&self, net: &Network, m: &Msg) -> R<(Vec<Fr>, Vec<Fr>)> {
        let c = run::check(&net.p, m)?;
        if !self.mine(&c) { return Err("the certificate is for another job".into()); }
        let outs = c.data[c.data.len() - self.l.tail() - self.l.outputs.len()..][..self.l.outputs.len()].to_vec();
        Ok((c.nul, outs))
    }
    /// Takes delivery of a sent note: the relay-signed certificate must be for this job and contain exactly this note. Returns a spendable note.
    /// An address is for a single note; keeping track of that is up to the caller (of two equal notes to one address only one can be spent).
    pub fn receive(&self, net: &Network, doc: &Msg, sent: &Sent, me: Fr, blind: Fr) -> R<Note> {
        if lang::address(me, blind) != sent.to { return Err("this note was not sent to this address of yours".into()); }
        let c = run::check(&net.p, doc)?;
        if !self.mine(&c) { return Err("the certificate is for another job".into()); }
        if !c.data[c.data.len() - self.l.tail()..][..self.l.gives.len()].contains(&sent.leaf()) { return Err("the certificate does not contain this note: the values or the certificate are wrong".into()); }
        Ok(Note { blind, exp: sent.exp, vals: sent.vals.clone() })
    }
    /// Is the result for this job? Program, expiry, scope, list and public values must match; signatures are not looked at.
    pub fn mine(&self, c: &run::Claimed) -> bool {
        let head = lang::public(&self.l, self.until, &c.nul, &c.once, self.scope(), self.ask(), self.root, &self.public, &[]);
        let all = c.public();
        c.once.len() == self.l.once() && c.once.first().copied() == self.exp.map(Fr::from) && c.program == run::id(&self.vk) && c.until == self.until && c.nul.len() == self.l.marks && all.len() == head.len() + self.l.outputs.len() + self.l.tail() && all[..head.len()] == head[..]
    }
    /// Everyone is counted once. If one mark comes with two different results, the network has more than `f` malicious relays; this is not hidden but reported as an error.
    pub fn tally(&self, net: &Network, docs: &[Msg]) -> R<BTreeMap<String, usize>> {
        if self.l.marks == 0 { return Err("the program has no mark: the number of distinct people cannot be known".into()); }
        let (mut seen, mut n) = (HashMap::new(), BTreeMap::new());
        for d in docs {
            let (nul, outs) = self.check(net, d)?;
            if let Some(o) = seen.insert(nul, outs.clone()) { if o != outs { return Err("two different approved results for the same person: the network cannot be trusted".into()); } continue; }
            *n.entry(self.l.outputs.iter().zip(&outs).map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(" ")).or_insert(0) += 1;
        }
        Ok(n)
    }
}
/// Longest history that can be carried without relay approval: each job carries the folder of the previous one.
const CHAIN: usize = 4;
/// Copies a job folder with its sub-jobs; known files only.
fn copy(from: &Path, to: &Path, deep: usize) -> R<()> {
    if deep >= CHAIN { return Err("job chain too long".into()); }
    std::fs::create_dir(to).map_err(|e| format!("{}: {e}", to.display()))?;
    for n in ["job.txt", "program.zk", "list.txt", "notes.txt", "line.txt", "setup.txt", "powers.bin", "key.pk"] { if from.join(n).exists() { std::fs::copy(from.join(n), to.join(n)).map_err(|e| format!("{}: {e}", from.join(n).display()))?; } }
    if from.join("from").exists() { copy(&from.join("from"), &to.join("from"), deep + 1)?; }
    Ok(())
}
const LIVE_TALLY: &str = "tally and --live cannot be used together: a sealed count waits for the box to close";
const SOLE: &str = "the key of a sealed job must be made jointly (zkp setup, then --setup): a single maker could isolate one person's vote with forged votes and have it opened";
/// The relays' reasons for refusing, most frequent first
fn why(e: Fail) -> String {
    let mut n = BTreeMap::new();
    for m in &e.0 { *n.entry(m.head.clone()).or_insert(0) += 1; }
    if n.is_empty() { return "not enough relays reachable".into(); }
    format!("not enough approvals: {}", n.iter().map(|(k, v)| format!("{v} relay: {}", match &k[..] { "409 ALREADY_USED" => "you gave a different answer in this job before", "409 NOTE_SPENT" => "this note was spent in another job or answer", "410 CLOSED" => "the job has closed", "507 JOB_FULL" => "the job has reached its answer limit", "405 NO_SEAL_KEY" => "the relay was started without the joint voting key", "403 BAD_SEAL" => "the seal does not match the relay's joint key", x => x })).collect::<Vec<_>>().join("; "))
}
