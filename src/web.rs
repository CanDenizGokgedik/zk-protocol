//! `zkp://<site key>@server:port/path`: a client that requests pages and shows a proof when needed, and sites. No relay needed.
//!
//! The handshake follows Noise NK (the client knows the site's X25519 key from the address), but it is not an existing Noise library and has not been audited:
//!   1. client: E, {GET path}            key: DH(E, S)
//!   2. site:   F, {200 body | 401 condition}   key: DH(E, S) and DH(E, F)
//!   3. client: {proof}   4. site: {200 body | 403}
//!
//! The condition is a program in the `lang` language; its text comes with the 401. If the client agrees it asks for the proving key before step 3 (KEYS). The site makes the key:
//! it is also the one verifying the proof, so no trusted setup is needed.
//! The `ask` in the proof is the hash of the whole handshake on both sides (S, E, F, path): the proof is valid only on that connection. A malicious site cannot
//! carry it to another site, and a listener cannot reuse it.
use crate::{chain::Book, door::{Door, Limits, Pass, State, Timed}, guard::{Guards, PAD}, node::Network, lang::{self, Circuit, Lang}, list::List, run, wire::*, zk};
use ark_bn254::Fr;
use chacha20poly1305::{aead::{Aead, KeyInit, Payload}, ChaCha20Poly1305, Nonce};
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};
use std::io::{Error, ErrorKind, Read, Result, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::{atomic::{AtomicU64, Ordering::SeqCst}, Arc, Mutex};
use std::time::{Duration, Instant, SystemTime};
use x25519_dalek::{PublicKey, StaticSecret};

pub const MAX_PAGE: usize = 16 << 20;
const MAX_REQ: usize = 16 << 10;
/// Connections a site serves at once, and the longest a visit may take: downloading the largest key and page over a slow line, and making the proof in between.
pub const DOOR: Limits = Limits { busy: 64, carry: 0, life: Duration::from_secs(300), room: 0, strict: false, copies: false };
/// The visitor gives up when the site says nothing for this long.
const PATIENCE: Duration = Duration::from_secs(30);
pub(crate) fn bad(s: impl Into<String>) -> Error { Error::new(ErrorKind::InvalidData, s.into()) }

#[derive(Clone, Debug, PartialEq)]
pub struct Url { pub site: [u8; 32], pub host: String, pub path: String }
impl Url {
    pub fn parse(s: &str) -> Option<Url> {
        let (key, rest) = s.strip_prefix("zkp://")?.split_once('@')?;
        let (host, path) = rest.split_once('/').map_or((rest, "/".into()), |(h, p)| (h, format!("/{p}")));
        host.rsplit_once(':')?.1.parse::<u16>().ok()?;
        if path.chars().any(char::is_control) { return None; }
        Some(Url { site: unhex(key)?.try_into().ok()?, host: host.into(), path })
    }
}

pub(crate) fn send(mut w: impl Write, b: &[u8]) -> Result<()> { w.write_all(&[&(b.len() as u32).to_be_bytes(), b].concat()) }
pub(crate) fn recv(mut r: impl Read, max: usize) -> Result<Vec<u8>> {
    let mut n = [0; 4];
    r.read_exact(&mut n)?;
    let n = u32::from_be_bytes(n) as usize;
    if n > max { return Err(bad("too long")); }
    let mut b = vec![]; // the length is the other side's claim: memory is allocated as data arrives
    r.take(n as u64).read_to_end(&mut b)?;
    if b.len() < n { return Err(ErrorKind::UnexpectedEof.into()); }
    Ok(b)
}
/// Key of one direction; every message uses a separate counter.
pub(crate) struct Seal { c: ChaCha20Poly1305, n: u64 }
impl Seal {
    pub(crate) fn new(secret: &[u8], hash: &[u8], who: &str) -> Self {
        let mut k = [0; 32];
        hkdf::Hkdf::<Sha256>::new(Some(hash), secret).expand(format!("zkp-web-v0|{who}").as_bytes(), &mut k).unwrap();
        Seal { c: ChaCha20Poly1305::new(&k.into()), n: 0 }
    }
    fn nonce(&mut self) -> Nonce { self.n += 1; let mut b = [0; 12]; b[4..].copy_from_slice(&self.n.to_be_bytes()); b.into() }
    pub(crate) fn put(&mut self, msg: &[u8], aad: &[u8]) -> Vec<u8> { let n = self.nonce(); self.c.encrypt(&n, Payload { msg, aad }).unwrap() }
    pub(crate) fn get(&mut self, msg: &[u8], aad: &[u8]) -> Result<Vec<u8>> { let n = self.nonce(); self.c.decrypt(&n, Payload { msg, aad }).map_err(|_| bad("decryption failed: the site does not own the key in the address, or the message is damaged")) }
}
pub(crate) fn hash(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for p in parts { h.update((p.len() as u64).to_be_bytes()); h.update(p); }
    h.finalize().into()
}
fn first(site: &[u8; 32], e: &[u8; 32]) -> [u8; 32] { hash(&[b"zkp-web-v0", site, e]) }
fn ask(h: &[u8; 32]) -> Fr { zk::to_field(&[&b"zkp-web-v0|ASK|"[..], h].concat()) }
pub(crate) fn split(e: &x25519_dalek::SharedSecret) -> Result<[u8; 32]> { if e.was_contributory() { Ok(e.to_bytes()) } else { Err(bad("weak key")) } }

/// How many times can a member enter a page?
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Once { /** unlimited; entries cannot be linked to each other */ No, /** once */ Ever, /** once on the given day (days since 1970, UTC) */ Day(u64) }
impl Once {
    fn text(self) -> String { match self { Once::No => "no".into(), Once::Ever => "ever".into(), Once::Day(d) => d.to_string() } }
    fn parse(s: &str) -> Option<Once> { match s { "no" => Some(Once::No), "ever" => Some(Once::Ever), d => d.parse().ok().map(Once::Day) } }
}
pub fn today() -> u64 { SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).map_or(0, |d| d.as_secs() / 86400) }
/// Scope of the mark. Both sides compute it separately: a site cannot ask for another site's scope to recognise the visitor.
fn scope(site: &[u8; 32], path: &str, once: Once) -> Fr {
    if once == Once::No { return Fr::from(0u64); }
    zk::to_field(&hash(&[b"zkp-web-v0|SCOPE", site, path.as_bytes(), once.text().as_bytes()]))
}
/// A banned earlier visit: which page, which entry limit (with its day) and the mark of the visit. The site does not know whose it is either.
#[derive(Clone, Debug, PartialEq)]
pub struct Ban { pub path: String, pub once: Once, pub mark: Fr }
impl Ban {
    pub fn text(&self) -> String { format!("{} {} {}", self.once.text(), fr(self.mark), self.path) }
    pub fn parse(s: &str) -> Option<Ban> {
        let mut i = s.splitn(3, ' ');
        let b = Ban { once: Once::parse(i.next()?)?, mark: unfr(i.next()?)?, path: i.next()?.into() };
        if b.once == Once::No || b.mark == Fr::from(0u64) || !b.path.starts_with('/') || b.path.chars().any(char::is_control) { None } else { Some(b) }
    }
    /// One ban per line; a damaged or too long list is None.
    pub fn list(s: &str) -> Option<Vec<Ban>> { let v = s.lines().map(Ban::parse).collect::<Option<Vec<_>>>()?; if v.len() > lang::BAN_MARKS { None } else { Some(v) } }
    /// The ban for a line in the log of one-time entries (`used`). The log holds the scope's day as a hash, searched backwards from `today`.
    pub fn from_used(site: &[u8; 32], line: &str, today: u64) -> Option<Ban> {
        let (k, rest) = line.split_once(' ')?;
        let (k, path) = (k.split(',').next()?, rest.split(' ').next()?.replace("%20", " ").replace("%25", "%"));
        let (s, mark) = (unfr(k.get(..64)?)?, unfr(k.get(64..)?)?);
        let once = [Once::Ever].into_iter().chain((0..=today.min(4000)).map(|d| Once::Day(today + 1 - d))).find(|o| scope(site, &path, *o) == s)?;
        Some(Ban { path, once, mark })
    }
}
/// Client and site build it separately: the scopes are always this site's, so a visit to another site cannot be asked about.
fn bans(site: &[u8; 32], v: &[Ban]) -> Option<lang::Bans> { lang::Bans::new(&v.iter().map(|b| (scope(site, &b.path, b.once), b.mark)).collect::<Vec<_>>()) }
/// The proof a page asks for: a `lang` program, its public values, the entry limit and the list the program uses.
#[derive(Clone, Debug, PartialEq)]
pub struct Need { pub program: String, pub public: Vec<Fr>, pub once: Once, pub list: Option<List>, /** visits banned by the site if the program contains `unbanned` */ pub bans: Vec<Ban> }
impl Need {
    /// Name of what the user agreed to: program, public values, kind of entry limit and issuer. The list version, ban list and day may change.
    pub fn id(&self) -> String {
        let once = match self.once { Once::No => "no", Once::Ever => "ever", Once::Day(_) => "day" };
        hex(&hash(&[b"zkp-web-v0|NEED", self.program.as_bytes(), frs(&self.public).as_bytes(), once.as_bytes(), self.list.as_ref().map_or(&[], |l| &l.issuer[..])]))
    }
}
#[derive(Clone, Debug, Default)]
pub struct Shown { pub marks: Vec<Fr>, pub outs: Vec<Fr>, pub proof: Vec<u8> }
/// Downloads the site's proving key. Calling it tells the site that the user agreed.
pub type Fetch<'a> = &'a mut dyn FnMut() -> Result<Vec<u8>>;
/// A wallet that can make the proof. `Err`: why it did not show one; the site only sees the connection close.
pub trait Wallet { fn prove(&self, site: &Url, need: &Need, ask: Fr, keys: Fetch) -> std::result::Result<Shown, String>; }
pub struct NoWallet;
impl Wallet for NoWallet { fn prove(&self, _: &Url, _: &Need, _: Fr, _: Fetch) -> std::result::Result<Shown, String> { Err("this page asks for a proof, but no wallet was given".into()) } }

/// Opens an address; makes and shows a proof if needed. Returns the page.
pub fn get(url: &Url, wallet: &dyn Wallet) -> Result<Vec<u8>> { visit(url, wallet).map(|x| x.1) }
/// Like `get`; also returns the page's real address (`/index.html` instead of `/`).
pub fn visit(url: &Url, wallet: &dyn Wallet) -> Result<(Url, Vec<u8>)> { visit_within(url, wallet, DOOR.life) }
/// Gives up after `life`, redirect included: a site sending byte by byte cannot hold the visitor longer.
pub fn visit_within(url: &Url, wallet: &dyn Wallet, life: Duration) -> Result<(Url, Vec<u8>)> {
    let end = Instant::now() + life;
    match once(url, wallet, end)? {
        Ok(b) => Ok((url.clone(), b)),
        Err(path) => { // only within the same site, and once
            let u = Url::parse(&format!("zkp://{}@{}{path}", hex(&url.site), url.host)).filter(|u| u.host == url.host).ok_or(bad("damaged redirect"))?;
            let b = once(&u, wallet, end)?.map_err(|_| bad("redirect loop"))?;
            Ok((u, b))
        }
    }
}
fn once(url: &Url, wallet: &dyn Wallet, end: Instant) -> Result<std::result::Result<Vec<u8>, String>> {
    let s = Timed::new(TcpStream::connect(&url.host)?, end).quiet(PATIENCE);
    let (e, site) = (StaticSecret::random_from_rng(rand::rngs::OsRng), PublicKey::from(url.site)); // needed twice, deleted when the session ends
    let (epub, h1) = (PublicKey::from(&e).to_bytes(), first(&url.site, PublicKey::from(&e).as_bytes()));
    let es = split(&e.diffie_hellman(&site))?;
    let hello = Seal::new(&es, &h1, "hello").put(Msg::new("GET").with("path", &url.path).encode().as_bytes(), &h1);
    send(s.clone(), &[&epub[..], &hello].concat())?;
    let r = recv(s.clone(), 32 + MAX_PAGE + 64)?;
    if r.len() < 32 { return Err(bad("short answer")); }
    let f: [u8; 32] = r[..32].try_into().unwrap();
    let ef = split(&e.diffie_hellman(&PublicKey::from(f)))?;
    let h2 = hash(&[&h1, &hello, &f]);
    let key = [es, ef].concat();
    let (mut out, mut inn) = (Seal::new(&key, &h2, "client"), Seal::new(&key, &h2, "site"));
    let (m, body) = open(&inn.get(&r[32..], &h2)?)?;
    if m.head == "200 OK" { return Ok(Ok(body)); }
    if m.head == "301 MOVED" { return Ok(Err(m.get("path").map_err(bad)?.into())); }
    if m.head != "401 PROVE" { return Err(bad(m.head)); }
    let need = Need { program: m.get("program").ok().and_then(unhex).and_then(|p| String::from_utf8(p).ok()).ok_or(bad("damaged program"))?, public: m.frs("public").map_err(bad)?,
        once: m.get("once").ok().and_then(Once::parse).ok_or(bad("damaged condition"))?, list: if body.is_empty() { None } else { Some(List::read(&body).ok_or(bad("the list's signature does not match"))?) },
        bans: m.get("bans").map_or(Some(vec![]), |b| Ban::list(&String::from_utf8(unhex(b)?).ok()?)).ok_or(bad("damaged ban list"))? };
    let mut fetch = || {
        send(s.clone(), &out.put(Msg::new("KEYS").with("form", "2").encode().as_bytes(), &h2))?;
        let (m, b) = open(&inn.get(&recv(s.clone(), MAX_PAGE + 64 + MAX_REQ)?, &h2)?)?;
        if m.head == "200 KEYS" { Ok(b) } else { Err(bad(m.head)) }
    };
    let p = wallet.prove(url, &need, ask(&h2), &mut fetch).map_err(bad)?;
    send(s.clone(), &out.put(Msg::new("PROOF").with("marks", frs(&p.marks)).with("outs", frs(&p.outs)).with("proof", hex(&p.proof)).encode().as_bytes(), &h2))?;
    let (m, body) = open(&inn.get(&recv(s.clone(), MAX_PAGE + 64 + MAX_REQ)?, &h2)?)?;
    if m.head == "200 OK" { return Ok(Ok(body)); }
    if Lang::parse(&need.program).is_ok_and(|l| l.turns > 0) { match &m.head[..] { ENTERED => return Err(bad(AGAIN)), UNGUARDED => return Err(bad(LOST)), _ => {} } }
    Err(bad(m.head))
}
/// Header + body
pub(crate) fn pack(head: &Msg, body: &[u8]) -> Vec<u8> { [head.encode().as_bytes(), body].concat() }
pub(crate) fn open(b: &[u8]) -> Result<(Msg, Vec<u8>)> {
    let i = b.windows(2).position(|w| w == b"\n\n").ok_or(bad("no header"))? + 2;
    let m = std::str::from_utf8(&b[..i]).ok().and_then(Msg::parse).ok_or(bad("damaged header"))?;
    Ok((m, b[i..].to_vec()))
}

/// A page's rule: a `lang` program, `public` values (name -> value) and the entry limit. The day of `Once::Day` is set at the moment of asking.
#[derive(Clone)]
pub struct Rule { pub program: String, pub public: HashMap<String, Fr>, pub once: Once }
struct Gate { l: Lang, public: Vec<Fr>, once: Once, /** for clients of v0.109 and earlier */ pk: Vec<u8>, small: Vec<u8>, vk: Vec<u8> }
/// The issuer's list. When the file changes the site uses the new one by itself; the issuer stays the one from startup.
struct Issuer { file: PathBuf, seen: Mutex<(Option<(SystemTime, u64)>, Arc<(Fr, List)>)> }
/// Ban file (`Ban::text` lines). Reread when it changes; with a damaged or missing file the current list stays, so bans are not lifted silently.
struct Banned { file: PathBuf, seen: Mutex<(Option<(SystemTime, u64)>, Arc<(Vec<Ban>, Fr)>)> }
impl Banned {
    fn read(f: &Path, site: &[u8; 32]) -> Result<(Vec<Ban>, Fr)> {
        let t = match std::fs::read_to_string(f) { Err(e) if e.kind() == ErrorKind::NotFound => String::new(), t => t? };
        let v = Ban::list(&t).ok_or(bad("the ban list is damaged or too long"))?;
        let d = bans(site, &v).ok_or(bad(format!("the ban list can hold at most {} separate pages and days", lang::BAN_SCOPES)))?.digest();
        Ok((v, d))
    }
    fn list(&self, site: &[u8; 32]) -> Arc<(Vec<Ban>, Fr)> {
        let mut s = self.seen.lock().unwrap();
        let at = std::fs::metadata(&self.file).and_then(|m| Ok((m.modified()?, m.len()))).ok();
        if at.is_some() && at != s.0 { if let Ok(x) = Self::read(&self.file, site) { *s = (at, Arc::new(x)); } }
        s.1.clone()
    }
}
pub fn list_file(p: &Path) -> Result<List> { List::parse(&std::fs::read_to_string(p)?).ok_or(bad("the list is damaged or its signature does not match")) }
impl Issuer {
    fn list(&self) -> Arc<(Fr, List)> {
        let mut s = self.seen.lock().unwrap();
        let at = std::fs::metadata(&self.file).and_then(|m| Ok((m.modified()?, m.len()))).ok();
        if at.is_some() && at != s.0 {
            // with a half-written, damaged or old file the current list stays, and it is tried again on the next request
            if let Some(l) = list_file(&self.file).ok().filter(|l| l.follows(&s.1.1)) { *s = (at, Arc::new((zk::tree(&l.leaves, None).0, l))); }
        }
        s.1.clone()
    }
}
/// The program's keys live in `dir`; made if missing. A damaged file is replaced.
/// Returns: the form in the file, the compact form for the wire, the verification key.
fn keys(l: &Lang, dir: &Path) -> Result<(Vec<u8>, Vec<u8>, Vec<u8>)> {
    let small = |k: &zk::Keys| lang::pack(k).filter(|b| b.len() <= MAX_PAGE).ok_or(bad("program too large"));
    let f = dir.join(format!("{}.pk", l.id()));
    if let Some((b, k)) = std::fs::read(&f).ok().and_then(|b| lang::keys(&b).map(|k| (b, k))) { return Ok((b, small(&k)?, lang::vk(&k))); }
    let b = lang::setup(l).map_err(bad)?;
    let k = lang::keys(&b).ok_or(bad("could not make the key"))?;
    let s = small(&k)?;
    std::fs::create_dir_all(dir)?;
    let tmp = dir.join(format!("{}.{}", l.id(), hex(&rand::random::<[u8; 8]>())));
    std::fs::write(&tmp, &b)?;
    std::fs::rename(&tmp, &f)?;
    Ok((b, s, lang::vk(&k)))
}
const ENTERED: &str = "409 ALREADY_ENTERED";
/// On a page with `times`: the record of this card did not know about an entry.
const AGAIN: &str = "this entry was used already, perhaps with a copy of your card on another device. Try again: the next one will be shown";
/// The entry does not go back to the card: a site could say this on purpose, to see the same entry again and link the two visits.
const LOST: &str = "the site cannot record entries right now. This entry is lost, because showing it again would let the site link two visits. Try again later";
/// The guards are unreachable or the site's log is behind; the same answer can be tried again.
pub const UNGUARDED: &str = "503 GUARDS_UNREACHABLE";
enum Page { File(PathBuf, Option<Gate>), /** a short address like `/`; redirects to the real path, otherwise one could enter twice through two paths */ Moved(String) }
/// Pages are listed at startup and the path must match letter by letter: a rule cannot be bypassed with `..`, double slashes or capital letters.
pub struct Site { key: StaticSecret, pages: HashMap<String, Page>, issuer: Option<Issuer>, banned: Option<Banned>, /** used marks and their log */ used: Mutex<(HashSet<String>, Option<Book>)>, guards: Option<Guarded> }
/// `owed`: entries that are written but whose page was not served because they have not reached the guards, and their answers
struct Guarded { g: Guards, tip: Arc<AtomicU64>, owed: Mutex<HashMap<String, String>> }
impl Site {
    /// `rules`: path -> condition. A path with a condition but no file is an error: a typo would silently open a page to everyone.
    /// `issuer`: the issuer's list file. `store`: folder of the program keys. `used`: log of one-time entries and answers; required for those rules, otherwise everyone could enter again after a restart.
    pub fn new(key: [u8; 32], dir: &Path, rules: HashMap<String, Rule>, issuer: Option<&Path>, store: &Path, used: Option<&Path>) -> Result<Self> {
        if used.is_none() && rules.values().any(|r| r.once != Once::No) { return Err(bad("a log file is needed for one-time entry")); }
        let mut gates = HashMap::new();
        for (path, r) in rules {
            let e = |s: String| bad(format!("{path}: {s}"));
            let l = Lang::parse(&r.program).map_err(e)?;
            if !l.gives.is_empty() || !l.takes.is_empty() { return Err(bad("give, send and take cannot be used on pages: there are no relays to sign the notes")); }
            if l.tally.is_some() { return Err(bad("tally cannot be used on pages: there are no relays to open the vote")); }
            if l.list && issuer.is_none() { return Err(e("the program asks for a list, but no issuer was given".into())); }
            if r.once != Once::No && l.marks == 0 { return Err(e("one-time use needs a mark line in the program".into())); }
            if r.once == Once::No && l.turns > 0 { return Err(e("times needs an entry limit: once or daily".into())); }
            if let Some(n) = r.public.keys().find(|n| !l.publics.contains(n)) { return Err(e(format!("the program has no such public: {n}"))); }
            let public = l.publics.iter().map(|n| r.public.get(n).copied().ok_or_else(|| e(format!("no value given for {n}")))).collect::<Result<_>>()?;
            let (pk, small, vk) = keys(&l, store)?;
            // if larger than an old client can read, only the compact form is kept
            let pk = if pk.len() > MAX_PAGE { vec![] } else { pk };
            gates.insert(path, Gate { l, public, once: r.once, pk, small, vk });
        }
        let issuer = match issuer { None => None, Some(f) => {
            let l = list_file(f)?;
            Some(Issuer { file: f.into(), seen: Mutex::new((None, Arc::new((zk::tree(&l.leaves, None).0, l)))) })
        } };
        let mut old = HashSet::new();
        let log = match used { None => None, Some(p) => {
            let (f, t) = Book::open(p)?; // the page of an unfinished last record was never served
            old = t.lines().filter(|l| !l.is_empty()).flat_map(|l| l.split(' ').next().unwrap_or("").split(',').map(String::from).collect::<Vec<_>>()).collect();
            Some(f)
        } };
        let mut pages = HashMap::new();
        let mut dirs = vec![(dir.to_path_buf(), String::new())];
        while let Some((d, at)) = dirs.pop() {
            for x in std::fs::read_dir(d)? {
                let x = x?;
                let name = x.file_name().into_string().map_err(|_| bad("file name is not UTF-8"))?;
                if name.starts_with('.') || name.chars().any(char::is_control) { continue; }
                let (to, t) = (format!("{at}/{name}"), x.file_type()?); // links are not followed: they may point outside the folder
                if t.is_dir() { dirs.push((x.path(), to)); continue; }
                if !t.is_file() { continue; }
                if name == "index.html" { pages.insert(format!("{at}/"), Page::Moved(to.clone())); }
                let r = gates.remove(&to);
                pages.insert(to, Page::File(x.path(), r));
            }
        }
        if let Some(p) = gates.keys().next() { return Err(bad(format!("there is a rule but no page: {p}"))); }
        Ok(Site { key: key.into(), pages, issuer, banned: None, used: Mutex::new((old, log)), guards: None })
    }
    /// Ban file for pages containing `unbanned`. If not given nobody is banned. If the file does not exist the list is empty and can be written later.
    pub fn with_bans(mut self, file: &Path) -> Result<Self> {
        let first = Banned::read(file, PublicKey::from(&self.key).as_bytes())?;
        self.banned = Some(Banned { file: file.into(), seen: Mutex::new((None, Arc::new(first))) });
        Ok(self)
    }
    /// Has the guards copy the log of one-time entries (`guard.rs`). `log`: the log given to `new`; `l`: the address in the first line of the guard file.
    pub fn with_guards(mut self, net: Network, log: &Path, l: TcpListener) -> std::result::Result<Self, String> {
        let tip = Arc::new(AtomicU64::new(self.used.lock().unwrap().1.as_ref().ok_or("no log")?.count()));
        let t = tip.clone();
        let g = Guards::start(net, crate::guard::key(&self.key.to_bytes()), log, move || t.load(SeqCst), l)?;
        self.guards = Some(Guarded { g, tip, owed: Mutex::default() });
        Ok(self)
    }
    /// If all marks are new, writes them to disk with the answer in one line. The page is sent only after that. Returns the reason if entry is refused.
    fn first_time(&self, marks: &[Fr], scope: Fr, note: &str) -> Result<Option<&'static str>> {
        let k: Vec<_> = marks.iter().map(|m| format!("{}{}", fr(scope), fr(*m))).collect();
        let all = k.join(",");
        if self.guards.as_ref().is_some_and(|g| !g.g.ready()) { return Ok(Some(UNGUARDED)); }
        {
            let mut u = self.used.lock().unwrap();
            if k.iter().enumerate().any(|(i, x)| u.0.contains(x) || k[..i].contains(x)) {
                // the page of this entry could not be served: wait without writing again. The answer cannot be changed, otherwise the page would differ from the answer in the log.
                if self.guards.as_ref().is_none_or(|g| g.owed.lock().unwrap().get(&all).is_none_or(|n| n != note)) { return Ok(Some(ENTERED)); }
            } else {
                let mut line = format!("{all} {note}");
                if self.guards.is_some() { line += &" ".repeat((PAD - (line.len() + 1) % PAD) % PAD); }
                let f = u.1.as_mut().ok_or(bad("no log"))?;
                f.add(&(line + "\n"))?;
                let n = f.count();
                u.0.extend(k);
                if let Some(g) = &self.guards { g.tip.store(n, SeqCst); g.owed.lock().unwrap().insert(all.clone(), note.into()); }
            }
        }
        let Some(g) = &self.guards else { return Ok(None) };
        if !g.g.kept() { return Ok(Some(UNGUARDED)); }
        Ok(if g.owed.lock().unwrap().remove(&all).is_some() { None } else { Some(ENTERED) }) // of two simultaneous requests one enters
    }
    pub fn id(&self) -> String { hex(PublicKey::from(&self.key).as_bytes()) }
    fn page(&self, p: &Path) -> Vec<u8> {
        match std::fs::File::open(p).and_then(|f| { let mut b = vec![]; f.take(MAX_PAGE as u64 + 1).read_to_end(&mut b)?; Ok(b) }) {
            Ok(b) if b.len() <= MAX_PAGE => pack(&Msg::new("200 OK"), &b),
            _ => pack(&Msg::new("500 UNREADABLE"), &[]),
        }
    }
    /// While it waits for the visitor, to send or to receive, the connection may be dropped to make room (`door.rs`).
    fn answer(&self, pass: &Pass) -> Result<()> {
        let s = &mut pass.s.clone();
        let r = recv(&mut *s, MAX_REQ)?;
        if r.len() < 32 { return Err(bad("short request")); }
        let e: [u8; 32] = r[..32].try_into().unwrap();
        let h1 = first(PublicKey::from(&self.key).as_bytes(), &e);
        let es = split(&self.key.diffie_hellman(&PublicKey::from(e)))?;
        let (m, _) = open(&Seal::new(&es, &h1, "hello").get(&r[32..], &h1)?)?;
        let fs = StaticSecret::random_from_rng(rand::rngs::OsRng);
        let f = PublicKey::from(&fs).to_bytes();
        let key = [es, split(&fs.diffie_hellman(&PublicKey::from(e)))?].concat();
        let h2 = hash(&[&h1, &r[32..], &f]);
        let (mut inn, mut out) = (Seal::new(&key, &h2, "client"), Seal::new(&key, &h2, "site"));
        let path = if m.head == "GET" { m.get("path").unwrap_or("") } else { "" };
        let page = self.pages.get(path);
        let mut asked = None;
        let say = match page {
            None => pack(&Msg::new("404 NO_PAGE"), &[]),
            Some(Page::Moved(to)) => pack(&Msg::new("301 MOVED").with("path", to), &[]),
            Some(Page::File(p, None)) => self.page(p),
            Some(Page::File(p, Some(g))) => {
                let (l, once) = (if g.l.list { self.issuer.as_ref().map(|i| i.list()) } else { None }, if let Once::Day(_) = g.once { Once::Day(today()) } else { g.once });
                let m = Msg::new("401 PROVE").with("program", hex(g.l.text.as_bytes())).with("public", frs(&g.public)).with("once", once.text());
                let mut public = g.public.clone();
                let m = if g.l.unbanned {
                    let b = self.banned.as_ref().map(|b| b.list(PublicKey::from(&self.key).as_bytes()));
                    public.push(b.as_ref().map_or_else(|| lang::Bans::new(&[]).unwrap().digest(), |b| b.1));
                    m.with("bans", hex(b.map_or(String::new(), |b| b.0.iter().map(|x| x.text() + "\n").collect()).as_bytes()))
                } else { m };
                let say = pack(&m, &l.as_ref().map_or(vec![], |l| l.1.bytes()));
                asked = Some((p, g, l.map_or(Fr::from(0u64), |l| l.0), once, public));
                say
            }
        };
        send(&mut *s, &[&f[..], &out.put(&say, &h2)].concat())?;
        let Some((p, g, root, once, public)) = asked else { return Ok(()) };
        let (mut m, _) = open(&inn.get(&recv(&mut *s, MAX_REQ)?, &h2)?)?;
        if m.head == "KEYS" {
            let k = if m.get("form") == Ok("2") { &g.small } else { &g.pk };
            send(&mut *s, &out.put(&if k.is_empty() { Msg::new("426 OLD_CLIENT").encode().into_bytes() } else { pack(&Msg::new("200 KEYS"), k) }, &h2))?;
            m = open(&inn.get(&recv(&mut *s, MAX_REQ)?, &h2)?)?.0;
        }
        // a visitor whose connection is already gone must not lose a one-time entry
        if !pass.state(State::Working) { return Err(ErrorKind::ConnectionAborted.into()); }
        let (marks, outs, proof) = (m.frs("marks").unwrap_or_default(), m.frs("outs").unwrap_or_default(), m.get("proof").ok().and_then(unhex).unwrap_or_default());
        let scope = scope(PublicKey::from(&self.key).as_bytes(), path, once);
        // the numbers are checked one by one: otherwise the boundary between marks and outputs could be shifted
        let ok = marks.len() == g.l.marks && outs.len() == g.l.outputs.len() && run::verify(&g.vk, &lang::public(&g.l, 0, &marks, &[], scope, ask(&h2), root, &public, &outs), &proof);
        let note = || [vec![path.replace('%', "%25").replace(' ', "%20")], g.l.outputs.iter().zip(&outs).map(|(n, v)| format!("{n}={v}")).collect()].concat().join(" ");
        let say = if !ok { pack(&Msg::new("403 INVALID_PROOF"), &[]) }
            else if let Some(why) = if once == Once::No { None } else { self.first_time(&marks, scope, &note())? } { pack(&Msg::new(why), &[]) }
            else { self.page(p) };
        // a one-time entry is already used up: its page is not cut off to make room, and holding a place this way costs an entry each time
        if once == Once::No { pass.state(State::Idle); }
        send(&mut *s, &out.put(&say, &h2))
    }
    /// Each connection in its own thread. When the site is full, the address with the most connections loses its oldest waiting one: someone who opens connections and stays silent cannot shut others out.
    pub fn serve(self: Arc<Self>, l: TcpListener) { self.serve_with(l, DOOR) }
    pub fn serve_with(self: Arc<Self>, l: TcpListener, lim: Limits) {
        let door = Door::new(lim);
        for s in l.incoming() {
            // out of file descriptors: make room instead of spinning
            let Ok(s) = s else { door.relieve(); std::thread::sleep(Duration::from_millis(10)); continue };
            let Some(pass) = door.enter(s) else { continue };
            let me = self.clone();
            std::thread::spawn(move || { let _ = me.answer(&pass); });
        }
    }
}

/// The user's card: secret identity, facts recorded by the issuer, and the list at hand.
#[derive(Clone)]
pub struct Card { pub sk: Fr, pub facts: Vec<(String, u64)>, pub list: Option<List>,
    /// What the user typed for this page (`input`).
    pub typed: HashMap<String, u64>,
    /// Name of the agreed condition (`Need::id`). A site cannot search for secret facts by changing its condition over and over: every change needs a new consent.
    pub allow: Option<String>,
    /// Record of the sites that banned an earlier visit. A site cannot find the owner of that visit by changing its ban list over and over: after the first hit
    /// no `unbanned` proof is given to the same site until the user says `forgive`. If None no record is kept and this protection is absent.
    pub hits: Option<PathBuf>,
    /// Record of the entries used on pages with `times`. Without it no proof is given to such a page: showing the same entry twice would link the two visits.
    pub turns: Option<PathBuf> }
/// Entries used so far: (who and where, number, last day it matters or 0). `who and where` is a hash with the secret identity; the file does not show which sites were visited.
struct Turns { file: PathBuf, _lock: std::fs::File, v: Vec<(String, u64, u64)> }
impl Turns {
    /// Holds a lock until dropped: two visits at the same time must not take the same number.
    fn open(file: &Path) -> std::result::Result<Turns, String> {
        use std::os::unix::fs::OpenOptionsExt;
        let e = |e: Error| format!("{}: {e}", file.display());
        let mut at = file.as_os_str().to_owned();
        at.push(".lock");
        let lock = std::fs::OpenOptions::new().create(true).append(true).mode(0o600).open(at).map_err(e)?;
        lock.lock().map_err(e)?;
        let t = match std::fs::read_to_string(file) { Ok(t) => t, Err(x) if x.kind() == ErrorKind::NotFound => String::new(), Err(x) => return Err(e(x)) };
        let line = |l: &str| { let mut i = l.split(' '); Some((i.next()?.to_string(), i.next()?.parse().ok()?, i.next()?.parse().ok()?)) };
        // a damaged record does not count as empty: entries would be shown twice
        let v = t.lines().map(line).collect::<Option<Vec<_>>>().ok_or(format!("{}: the record of used entries is damaged", file.display()))?;
        Ok(Turns { file: file.into(), _lock: lock, v })
    }
    /// The first unused number
    fn next(&self, tag: &str, most: u64) -> std::result::Result<u64, String> {
        (1..=most).find(|n| !self.v.iter().any(|x| x.0 == tag && x.1 == *n)).ok_or(format!("you have used all {most} entries; no proof was sent"))
    }
    fn save(mut self) -> std::result::Result<(), String> {
        use std::os::unix::fs::OpenOptionsExt;
        self.v.retain(|x| x.2 == 0 || x.2 + 2 >= today()); // a site's date may be off by a day
        let mut tmp = self.file.as_os_str().to_owned();
        tmp.push(".tmp");
        let t: String = self.v.iter().map(|x| format!("{} {} {}\n", x.0, x.1, x.2)).collect();
        let put = || { let mut f = std::fs::OpenOptions::new().create(true).write(true).truncate(true).mode(0o600).open(&tmp)?; f.write_all(t.as_bytes())?; f.sync_all()?; drop(f); std::fs::rename(&tmp, &self.file) };
        put().map_err(|e| format!("{}: {e}; no proof was sent", self.file.display()))
    }
}
const HIT: &str = "the site has banned one of your earlier visits; no proof was sent";
impl Card {
    /// The list must carry the issuer's signature and not be older than the one at hand: whoever asks cannot single the user out with a small personal list.
    pub(crate) fn trusts(&self, n: &List) -> std::result::Result<(), String> {
        let mine = self.list.as_ref().ok_or("an issuer's list is needed and you have none")?;
        if n.issuer != mine.issuer { return Err("an issuer other than the one on your card is requested".into()); }
        if !n.follows(mine) { return Err("the received list is older than or different from the one you have".into()); }
        Ok(())
    }
    fn hit(&self) -> std::result::Result<Vec<String>, String> {
        let Some(f) = &self.hits else { return Ok(vec![]) };
        // an unreadable record does not count as empty: otherwise the protection would be lifted silently
        match std::fs::read_to_string(f) { Ok(t) => Ok(t.lines().map(String::from).collect()), Err(e) if e.kind() == ErrorKind::NotFound => Ok(vec![]), Err(e) => Err(format!("{}: {e}", f.display())) }
    }
    /// Proofs may be given to the site again. If the ban was really lifted, the user learns it from the site and says so.
    pub fn forgive(&self, site: &[u8; 32]) -> std::result::Result<bool, String> {
        let (Some(f), v, s) = (&self.hits, self.hit()?, hex(site)) else { return Ok(false) };
        if !v.contains(&s) { return Ok(false); }
        std::fs::write(f, v.iter().filter(|x| **x != s).map(|x| format!("{x}\n")).collect::<String>()).map_err(|e| format!("{}: {e}", f.display()))?;
        Ok(true)
    }
    fn turns(&self) -> std::result::Result<Turns, String> { Turns::open(self.turns.as_ref().ok_or("this page limits entries, and your card has no file to record them")?) }
    fn tag(&self, u: &Url, once: Once) -> String { hex(&hash(&[b"zkp-web-v0|TURN", fr(self.sk).as_bytes(), fr(scope(&u.site, &u.path, once)).as_bytes()])) }
    /// `turn`: number of the entry on a page with `times`; if None the next one is tried without recording it.
    fn ready(&self, u: &Url, need: &Need, ask: Fr, turn: Option<u64>) -> std::result::Result<Circuit, String> {
        let l = Lang::parse(&need.program)?;
        if l.text != need.program { return Err("the site sent its program with comments".into()); } // the text shown and the text identified must be the same
        if need.public.len() != l.publics.len() || l.list != need.list.is_some() || !l.unbanned && !need.bans.is_empty() { return Err("the site's condition is damaged".into()); }
        if let Some(n) = &need.list {
            self.trusts(n)?;
        }
        if l.turns > 0 && need.once == Once::No { return Err("the site's condition is damaged".into()); }
        if let Once::Day(d) = need.once { if d.abs_diff(today()) > 1 { return Err("the site's date is wrong".into()); } }
        let banned = bans(&u.site, &need.bans).ok_or("the site's ban list is damaged")?;
        if l.unbanned {
            let s = hex(&u.site);
            if self.hit()?.contains(&s) { return Err("this site banned one of your earlier visits before; its ban list was not checked again. If you know the ban was lifted, allow it with `zkp forgive`: the site may then link your old visit to the new one".into()); }
            if banned.holds(self.sk) {
                if let Some(f) = &self.hits {
                    use std::os::unix::fs::OpenOptionsExt; // it shows which sites were visited: readable only by its owner
                    std::fs::OpenOptions::new().create(true).append(true).mode(0o600).open(f).and_then(|mut w| { w.write_all(format!("{s}\n").as_bytes())?; w.sync_all() })
                        .map_err(|e| format!("{HIT}. WARNING: this could not be recorded ({e}); do not try to enter this site again"))?;
                }
                return Err(HIT.into());
            }
        }
        let turn = match turn { None if l.turns > 0 => self.turns()?.next(&self.tag(u, need.once), l.turns)?, t => t.unwrap_or(1) };
        self.fill_with(l, turn, &need.public, banned, need.list.as_ref().map_or(&[], |l| &l.leaves), &[], &[], 0, scope(&u.site, &u.path, need.once), ask, None)
    }
    /// Fills in the program with the facts on the card and solves it; checking consent and list is up to the caller.
    #[allow(clippy::too_many_arguments)]
    pub fn fill(&self, l: Lang, public: &[Fr], leaves: &[Fr], held: &[lang::Note], to: &[Fr], until: u64, scope: Fr, ask: Fr, seal: Option<&crate::seal::Group>) -> std::result::Result<Circuit, String> {
        self.fill_with(l, 1, public, lang::Bans::new(&[]).unwrap(), leaves, held, to, until, scope, ask, seal)
    }
    #[allow(clippy::too_many_arguments)]
    fn fill_with(&self, l: Lang, turn: u64, public: &[Fr], bans: lang::Bans, leaves: &[Fr], held: &[lang::Note], to: &[Fr], until: u64, scope: Fr, ask: Fr, seal: Option<&crate::seal::Group>) -> std::result::Result<Circuit, String> {
        let mut c = Circuit::empty(l);
        c.x.secret.insert("me".into(), self.sk);
        if c.l.turns > 0 { c.x.secret.insert(lang::TURN.into(), turn.into()); }
        for n in &c.l.secrets { c.x.secret.insert(n.clone(), self.facts.iter().find(|f| f.0 == *n).ok_or(format!("your card lacks this fact: {n}"))?.1.into()); }
        // the card may also hold values for other programs
        let typed = c.l.spread(&self.typed.iter().filter(|(k, _)| k.split_once('#').is_none_or(|(b, _)| c.l.arrays.contains_key(b))).map(|(k, v)| (k.clone(), *v)).collect())?;
        for (n, _) in &c.l.inputs { c.x.secret.insert(n.clone(), (*typed.get(n).ok_or(format!("you must fill in this value: {n}"))?).into()); }
        (c.x.until, c.x.scope, c.x.ask, c.x.public, c.x.bans) = (until, scope, ask, public.to_vec(), bans);
        if c.l.unbanned { c.x.public.push(c.x.bans.digest()); }
        let mut free: Vec<_> = held.iter().filter(|n| leaves.contains(&n.leaf(self.sk))).collect();
        for i in 0..c.l.takes.len() {
            let k = free.iter().position(|n| n.vals.len() == c.l.takes[i]).ok_or("you have no note usable for this job")?;
            c.x.notes[i] = free.remove(k).clone();
        }
        if to.len() != c.l.sends() { return Err(format!("this program needs {} receiver addresses, {} given (--to)", c.l.sends(), to.len())); }
        // two equal notes to the same address are a single note: the receiver could spend only one
        if (1..to.len()).any(|i| to[..i].contains(&to[i])) { return Err("two notes cannot be sent to the same address; ask the receiver for a new one".into()); }
        c.x.to = to.to_vec();
        if let Some(g) = seal { c.seal_with(g); }
        c.solve(leaves)
    }
    /// Values that will go to the site in the clear if agreed. Sends nothing.
    pub fn preview(&self, u: &Url, need: &Need) -> std::result::Result<Vec<(String, Fr)>, String> { let c = self.ready(u, need, 0u64.into(), None)?; Ok(c.l.outputs.iter().cloned().zip(c.x.outs).collect()) }
}
impl Wallet for Card {
    fn prove(&self, u: &Url, need: &Need, ask: Fr, keys: Fetch) -> std::result::Result<Shown, String> {
        let id = need.id();
        if self.allow.as_ref() != Some(&id) { return Err(format!("you have not consented to this condition. Requested:\n{}\nconsent code: {id}", describe(need))); }
        let most = Lang::parse(&need.program)?.turns;
        // the number is recorded before anything is sent: if the program stops halfway an entry is lost, but none is shown twice
        let turn = if most > 0 {
            self.ready(u, need, ask, None)?; // nothing is recorded if the condition does not hold
            let (mut t, tag) = (self.turns()?, self.tag(u, need.once));
            let n = t.next(&tag, most)?;
            t.v.push((tag, n, if let Once::Day(d) = need.once { d } else { 0 }));
            t.save()?;
            Some(n)
        } else { None };
        let mut go = || {
            let c = self.ready(u, need, ask, turn)?;
            let k = lang::keys(&keys().map_err(|e| e.to_string())?).ok_or("the site's proving key is damaged")?;
            let (marks, outs) = (c.x.marks.clone(), c.x.outs.clone());
            Ok(Shown { marks, outs, proof: lang::prove(&k, c)? })
        };
        go().inspect_err(|_| if let Some(n) = turn { self.give_back(u, need, n); })
    }
}
impl Card {
    /// Only for a number that was not shown to the site. If it cannot be written, one entry is lost.
    fn give_back(&self, u: &Url, need: &Need, n: u64) {
        let tag = self.tag(u, need.once);
        if let Ok(mut t) = self.turns() { t.v.retain(|x| x.0 != tag || x.1 != n); let _ = t.save(); }
    }
}
/// The entry limit in words; `turns`: the program's `times`
pub fn limit(once: Once, turns: u64) -> String {
    match (once, turns) { (Once::No, _) => "unlimited".into(), (Once::Ever, 0) => "once".into(), (Once::Ever, n) => format!("{n} times"), (Once::Day(_), 0) => "once a day".into(), (Once::Day(_), n) => format!("{n} times a day") }
}
/// What the consent screen says about the ban list: its size is shown, because a site could narrow the user down by ruling out earlier visits with a personal list.
pub fn ban_note(n: &Need) -> String { format!("it learns that none of the {} earlier visits banned by the site is yours; if you are banned no proof is sent", n.bans.len()) }
/// Plain text description of the condition
pub fn describe(n: &Need) -> String {
    let Ok(l) = Lang::parse(&n.program) else { return "damaged program".into() };
    let mut o: Vec<String> = l.text.lines().map(|x| format!("  {x}")).collect();
    o.extend(l.shown(&n.public).iter().map(|v| format!("  ({v})")));
    if let Some(l) = &n.list { o.push(format!("  ({} people in the list)", l.alive())); }
    if l.unbanned { o.push(format!("  {}", ban_note(n))); }
    o.extend(l.told().iter().map(|t| format!("  sent to the site in the clear: {t}")));
    o.push(format!("  entry: {}", limit(n.once, l.turns)));
    o.join("\n")
}
