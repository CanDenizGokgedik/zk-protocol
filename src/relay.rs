//! Relay: no consensus, relays do not talk to each other. Safety comes only from quorum intersection.
//! Every message that changes state is written to disk before the approval is returned.
use crate::attest::Shape;
use crate::{batch, chain::{self, Chain}, gate::*, run, tape::Tape, token, wire::*, zk};
use ark_bn254::Fr;
use ark_ff::Zero;
use ed25519_dalek::{Signature, Signer, SigningKey, Verifier, VerifyingKey};
use sha2::{Digest, Sha256};
use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::fs::File;
use std::io::{Read, Seek, SeekFrom, Write};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

/// Three shared lists: reservations, closings, and the approved roots of those two.
pub type Kind = u8;
pub const RESERVED: Kind = 0;
pub const CLOSED: Kind = 1;
pub const ROOTS: Kind = 2;
/// Most leaves in a SET message: the work a single message can cause stays bounded.
pub const CHUNK: usize = 256;
const MAX_ROOTS: usize = 4096;
/// How many of a publisher's approved, undropped roots are kept at most. Quotas are separate: nobody can push out someone else's roots.
const PUB_ROOTS: usize = 512;
/// Requests at most this much older than the relay's own epoch are accepted: time to finish an incomplete step.
pub const GRACE: u64 = 8;
/// List entries may be deleted after this many epochs. No leaf of a reservation is needed later (as long as drift between relays
/// does not exceed GRACE). This is only about availability: the safety of money does not depend on whether lists are deleted.
pub const KEEP: u64 = zk::LIFE + 3 * GRACE + 1;
/// 8 steps in a row per account, then one every 10 minutes.
const RATE: (u32, Duration) = (8, Duration::from_secs(600));
/// Votes for new list roots per publisher: 256 in a row, then one every 10 minutes. Growing an empty list to 16384 leaves takes ~100 roots.
/// Without this a malicious publisher could get unlimited roots approved with made-up epoch numbers and push honest roots out of the shared list of roots.
pub const HEAD_RATE: (u32, Duration) = (256, Duration::from_secs(600));
/// Epoch number `TICK + t` means the list published at beat t: its length is free, but one root is approved per publisher and beat.
pub const TICK: usize = 1 << 39;
const TICKS: usize = 4;
pub const TOP_RATE: (u32, Duration) = (256, Duration::from_secs(60));

#[derive(Clone)]
pub struct Params { pub n: usize, pub f: usize, pub q: usize, /// Size of the list window; the same for everyone in the network, a power of 2
    pub cap: usize, /// Units burned when opening an account: the price of a fake account
    pub fee: u64, pub keys: Vec<VerifyingKey>, pub genesis: HashMap<String, String>, /// The relays' fixed token keys; if empty no tokens are requested
    pub tokens: Vec<Id>, /// Network without a list: the relays' joint signing keys (`attest.rs`). If set, `SPEND` and `PASS` are shown by signature instead of a list; all clients must use the same path.
    pub seals: Option<Arc<crate::attest::Seals>> }
impl Params {
    pub fn check(&self) { assert!(self.n <= 64 && self.n > 3 * self.f && self.q > 2 * self.f && self.q <= self.strong() && self.keys.len() == self.n
        && self.cap.is_power_of_two() && self.cap > 1 && self.cap <= 1 << zk::DEPTH && self.fee < 1 << 40); }
    pub fn strong(&self) -> usize { self.n - self.f }
    /// Most different copies of a slot that can be accepted in a zone of s relays.
    pub fn k(&self, s: usize) -> u64 { (s.saturating_sub(self.f) / (self.q - self.f)).max(1) as u64 }
    pub fn lock(&self, s: usize) -> u64 { if s == 0 { 0 } else { self.k(s) * zk::SLOTS as u64 } }
    /// With this many approvals inside the zone no other copy can be accepted.
    pub fn fin(&self, s: usize) -> usize { (s + self.f + 1).saturating_sub(self.q).max(self.q) }
    pub fn all(&self) -> u64 { u64::MAX >> (64 - self.n) }
    pub fn sig_ok(&self, i: usize, stmt: &str, sig: &str) -> bool {
        let (Some(k), Some(b)) = (self.keys.get(i), unhex(sig)) else { return false };
        Signature::from_slice(&b).map(|s| k.verify(stmt.as_bytes(), &s).is_ok()).unwrap_or(false)
    }
    /// cert: "i=signature,i=signature"; distinct relays are counted.
    pub fn cert_ok(&self, stmt: &str, cert: &str, need: usize, zone: u64) -> bool {
        let mut seen = HashSet::new();
        for p in cert.split(',').take(self.n) {
            if let Some((i, s)) = p.split_once('=') {
                if let Ok(i) = i.parse::<usize>() { if i < self.n && zone >> i & 1 == 1 && self.sig_ok(i, stmt, s) { seen.insert(i); } }
            }
        }
        seen.len() >= need
    }
}
impl Params {
    /// Verifies the certificate; returns it rewritten with known fields only and, if any, its list leaf (closing?, leaf).
    pub fn cert_leaf(&self, m: &Msg) -> R<(Msg, Vec<(Kind, Fr)>)> { self.cert_parts(m, false, false) }
    /// `own`: a line read from the relay's own log. It was checked before being written; whoever can modify the file could also write an unsigned `OLD` line.
    /// Checking again would add ~0.2 ms per certificate to startup, plus one more proof for a payment.
    /// `split`: the split proof is checked by the caller (`split_job`).
    fn cert_parts(&self, m: &Msg, own: bool, split: bool) -> R<(Msg, Vec<(Kind, Fr)>)> {
        let (c, k) = (m.get("cert")?, m.get("kind")?);
        if c.len() > self.n * 140 { return Err("400 BAD cert".into()); }
        let out = Msg::new("CERT zkp://net/pool").with("kind", k).with("cert", c);
        let zone = || Ok::<_, String>(num::<u64>(m, "zone")? & self.all());
        let ok = |stmt: &str, need, zone| if own || self.cert_ok(stmt, c, need, zone) { Ok(()) } else { Err("403 BAD_CERT".to_string()) };
        match k {
            "FINAL" => {
                let (nf, x, z) = (m.fr("nf")?, m.fr("x")?, zone()?);
                ok(&spend_stmt(&fr(nf), &fr(x), z), self.fin(z.count_ones() as usize), z)?;
                Ok((out.with("nf", fr(nf)).with("x", fr(x)).with("zone", z.to_string()), vec![(CLOSED, zk::closed(nf, x.is_zero()))]))
            }
            "PAID" => { // a weak approval is enough: every copy with q approvals is backed by locked funds (Theorem 1)
                let (nf, l1, l2, vc, z) = (m.fr("nf")?, m.fr("l1")?, m.fr("l2")?, m.fr("vc")?, zone()?);
                ok(&spend_stmt(&fr(nf), &fr(zk::mix(zk::split(l1, l2), vc)), z), self.q, z)?;
                // If the split were not exact, two shares together could exceed the slot value.
                let pf = m.get("split")?;
                if !own && !split && !zk::verify(zk::k_split(), &[l1, l2, vc], &unhex(pf).ok_or("400 BAD proof")?) { return Err("403 BAD_SPLIT".into()); }
                Ok((out.with("nf", fr(nf)).with("l1", fr(l1)).with("l2", fr(l2)).with("vc", fr(vc)).with("split", pf).with("zone", z.to_string()),
                    vec![(CLOSED, zk::paid(nf, l1)), (CLOSED, zk::paid(nf, l2))]))
            }
            "HEAD" => { // a root with n-f approvals: honest relays checked its leaves one by one
                let (j, l, g, n, root) = (num::<usize>(m, "pub")?, kind_of(m, "list")?, num::<usize>(m, "gen")?, num::<usize>(m, "count")?, m.fr("root")?);
                if l == ROOTS { return Err("400 BAD list".into()); }
                ok(&head_stmt(j, l, g, n, &fr(root)), self.strong(), self.all())?;
                Ok((out.with("pub", j.to_string()).with("list", m.get("list")?).with("gen", g.to_string()).with("count", n.to_string()).with("root", fr(root)), vec![(ROOTS, zk::anchor(l, root))]))
            }
            "CLAIM" => {
                let (a, new, g, seq) = (fr(m.fr("acct")?), fr(m.fr("new")?), frs(&m.frs("sigma")?), num::<u64>(m, "seq")?);
                ok(&step_stmt(&a, seq, &new, "-", &g), self.strong(), self.all())?;
                Ok((out.with("acct", a).with("new", new).with("seq", seq.to_string()).with("sigma", g), vec![]))
            }
            "BATCH" => {
                let (l, z) = (m.fr("leaf")?, zone()?);
                ok(&batch_stmt(&fr(l), z), self.fin(z.count_ones() as usize), z)?;
                Ok((out.with("leaf", fr(l)).with("zone", z.to_string()), vec![(CLOSED, l)]))
            }
            "ROLL" => {
                let (a, new, r, g) = (fr(m.fr("acct")?), fr(m.fr("new")?), m.fr("r")?, fr(m.fr("sigma")?));
                let seq: u64 = num(m, "seq")?;
                ok(&step_stmt(&a, seq, &new, &fr(r), &g), self.strong(), self.all())?;
                Ok((out.with("acct", a).with("new", new).with("r", fr(r)).with("seq", seq.to_string()).with("sigma", g), vec![(RESERVED, r)])) // r may be padding; the relay cannot tell
            }
            _ => Err("400 BAD kind".into()),
        }
    }
}
/// A `pay|<hash>` event is the `zk::split` value itself; other events are hashed.
pub fn event_x(event: &str) -> Fr { event.strip_prefix("pay|").and_then(unfr).unwrap_or_else(|| hash_x(event)) }
fn hash_x(event: &str) -> Fr { zk::to_field(format!("zkp-v0|{event}").as_bytes()) }
/// Hash of the one-time key as in the proof, and the event signature.
pub fn tag(key: &str) -> Fr { zk::to_field(format!("zkp-v0|KEY|{key}").as_bytes()) }
pub fn once_ok(key: &str, stmt: &str, sig: &str) -> bool {
    let (Some(k), Some(s)) = (unhex(key).and_then(|b| b.try_into().ok()), unhex(sig)) else { return false };
    let (Ok(k), Ok(s)) = (VerifyingKey::from_bytes(&k), Signature::from_slice(&s)) else { return false };
    k.verify_strict(stmt.as_bytes(), &s).is_ok()
}
pub fn spend_stmt(nf: &str, x: &str, zone: u64) -> String { format!("zkp-v0|SPEND|{nf}|{x}|{zone}") }
pub fn batch_stmt(leaf: &str, zone: u64) -> String { format!("zkp-v0|BATCH|{leaf}|{zone}") }
pub fn head_stmt(publisher: usize, closed: Kind, gen: usize, n: usize, root: &str) -> String { format!("zkp-v0|HEAD|{publisher}|{closed}|{gen}|{n}|{root}") }
/// List lengths that may be published: at most 4 significant bits. A new member waits for at most ~12.5% growth; few roots are in use.
pub fn on_grid(n: usize) -> bool { n > 0 && n.trailing_zeros() + 4 >= usize::BITS - n.leading_zeros() }
/// The list of roots is also published every 4 roots. On the sparse grid a new root would wait for new roots worth an eighth of the whole history
/// (`tools/listing.py`); that list grows only as the grids of the others advance anyway.
pub fn listed_at(k: Kind, n: usize) -> bool { on_grid(n) || k == ROOTS && n > 0 && n.is_multiple_of(4) }
pub fn kind(m: &Msg) -> R<Kind> { kind_of(m, "kind") }
fn kind_of(m: &Msg, k: &str) -> R<Kind> { match m.get(k)? { "RESERVED" => Ok(RESERVED), "CLOSED" => Ok(CLOSED), "ROOTS" => Ok(ROOTS), _ => Err("400 BAD kind".into()) } }
/// sigma must be signed too: otherwise the same step could show different reservations closed at different relays and give an extra refund.
pub fn step_stmt(acct: &str, seq: u64, new: &str, r: &str, sigma: &str) -> String { format!("zkp-v0|STEP|{acct}|{seq}|{new}|{r}|{sigma}") }

/// Appends at most CHUNK leaves to a known list (root `base`; empty if none).
struct SetReq { closed: Kind, base: Option<String>, leaves: Vec<Fr>, names: Vec<String> }
impl SetReq {
    fn parse(m: &Msg) -> R<Self> {
        let closed = kind(m)?;
        let base = if m.get("base").is_ok() { Some(fr(m.fr("base")?)) } else { None };
        let leaves = m.frs("leaves")?;
        if leaves.len() > CHUNK { return Err("400 TOO_MANY_LEAVES".into()); }
        let names = leaves.iter().map(|v| fr(*v)).collect();
        Ok(SetReq { closed, base, leaves, names })
    }
    fn extend(&self, mut f: zk::Frontier) -> (String, zk::Frontier) {
        self.leaves.iter().for_each(|l| f.push(*l));
        (fr(f.root()), f)
    }
}

/// A sequence that only grows. Epoch g is the window [g*cap/2, g*cap/2 + cap): each window starts with the second half of the previous one,
/// so once the first window is full no current list is shorter than cap/2.
/// Old epochs are deleted; `base` is the position in the sequence of the first entry of `all`, always a multiple of cap/2.
struct List { cur: zk::Frontier, base: usize, all: VecDeque<Item>, /** epoch -> roots of all grid lengths, in increasing order */ heads: Vec<Vec<(usize, String)>> }

/// `at`: local epoch in which it was added. `line`: its line in the log file (only used on reopening). `again`: if deleted, its certificate can be submitted and listed again.
struct Item { leaf: Id, /** with `pack` */ cert: Box<[u8]>, at: u64, line: usize, again: bool }

/// The log. Order is fixed under the relay lock, but there it is only written to memory. One of the waiters writes all accumulated messages
/// to disk and syncs; the others wait for it.
/// Only the holder of `busy` uses `f`.
struct Log { /** number of the last record in the file at startup */ base: u64, f: Mutex<(File, Chain)>, path: std::path::PathBuf, st: Mutex<LogState>, cv: Condvar }
#[derive(Default)]
struct LogState { buf: String, written: u64, synced: u64, syncs: u64, busy: bool, dead: bool, tidying: bool }
impl Log {
    fn push(&self, m: &Msg) { let mut s = self.st.lock().unwrap(); s.buf += &m.encode(); s.written += 1; }
    /// Does not return before messages up to `upto` are on disk. After a disk error this relay can never approve again: memory and disk have diverged.
    fn wait(&self, upto: u64) {
        let mut s = self.st.lock().unwrap();
        loop {
            assert!(!s.dead, "could not write the relay log");
            if s.synced >= upto { return; }
            if s.busy { s = self.cv.wait(s).unwrap(); continue; }
            s.busy = true;
            let (buf, w) = (std::mem::take(&mut s.buf), s.written);
            drop(s);
            let ok = {
                let (mut f, mut out) = (self.f.lock().unwrap(), String::with_capacity(buf.len() + buf.len() / 8));
                f.1.seal(&buf, &mut out); // the hash is taken here, outside the relay lock
                f.0.write_all(out.as_bytes()).and_then(|_| f.0.sync_all()).is_ok()
            };
            s = self.st.lock().unwrap();
            (s.busy, s.dead, s.syncs) = (false, !ok, s.syncs + 1);
            if ok { s.synced = w; }
            self.cv.notify_all();
        }
    }
}
impl Log {
    /// Pauses disk writes and runs `g`. Votes accumulate in memory meanwhile and their answers wait. If `g` says "the file can no longer be trusted" (true), the relay goes silent.
    fn alone<T>(&self, g: impl FnOnce(&mut (File, Chain)) -> (std::io::Result<T>, bool)) -> std::io::Result<T> {
        let mut s = self.st.lock().unwrap();
        while s.busy { s = self.cv.wait(s).unwrap(); }
        if s.dead { return Err(std::io::Error::other("could not write the relay log")); }
        s.busy = true;
        drop(s);
        let (x, dead) = g(&mut self.f.lock().unwrap());
        s = self.st.lock().unwrap();
        (s.busy, s.dead) = (false, dead);
        self.cv.notify_all();
        x
    }
}
pub(crate) fn sync_dir(path: &std::path::Path) -> std::io::Result<()> {
    path.parent().map_or(Ok(()), |d| File::open(if d.as_os_str().is_empty() { std::path::Path::new(".") } else { d })?.sync_all())
}
/// `last`: number of the last line
fn write_lines(path: &std::path::Path, lines: &[Cow<str>], last: u64) -> std::io::Result<(File, Chain)> {
    let _ = std::fs::remove_file(path); // the identity of an unfinished old file must not pass to the new one: a copy holder would take it for a continuation of the old one
    let (mut f, mut c, mut out) = (std::fs::OpenOptions::new().write(true).create_new(true).open(path)?, Chain::ending(last, lines.len()), String::new());
    let mut w = std::io::BufWriter::new(&f);
    for x in lines { out.clear(); c.seal(&format!("{x}\n\n"), &mut out); w.write_all(out.as_bytes())?; }
    w.flush()?;
    drop(w);
    f.flush()?;
    Ok((f, c))
}
/// The answer cannot be sent before this wait ends. An approval that writes nothing new waits too: the vote it relies on may not be on disk yet.
type Ticket = Option<(Arc<Log>, u64)>;
fn settle(a: Msg, t: Ticket) -> Msg {
    if let Some((l, n)) = t { l.wait(n); }
    a
}

/// The proof to verify, and the error to return if it fails.
pub(crate) enum Key { Own(&'static zk::Keys), /** verification key of a foreign program; decoded outside the lock */ App(Vec<u8>),
    /** a proof that verifies the joint signature inside, and its circuit */ Sealed(Arc<crate::attest::Seals>, Shape),
    /** a signature certificate: `(params, text, certificate, minimum, zone)`; so nobody gets signatures checked under the lock for free */ Cert(Box<(Arc<Params>, String, String, usize, u64)>) }
impl PartialEq for Key { fn eq(&self, o: &Self) -> bool { match (self, o) { (Key::Own(a), Key::Own(b)) => std::ptr::eq(*a, *b), (Key::App(a), Key::App(b)) => a == b, (Key::Sealed(a, k), Key::Sealed(b, l)) => Arc::ptr_eq(a, b) && k == l, (Key::Cert(a), Key::Cert(b)) => (&a.1, &a.2, a.3, a.4) == (&b.1, &b.2, b.3, b.4), _ => false } } }
#[derive(PartialEq)]
pub struct Job { key: Key, pubs: Vec<Fr>, proof: Vec<u8>, err: &'static str }
/// The split proof in a `PAID` certificate; `None` for another certificate or a missing field
fn split_job(m: &Msg) -> Option<Arc<Job>> {
    if m.get("kind").ok()? != "PAID" { return None; }
    let l = |k| m.fr(k).ok();
    Some(Arc::new(Job { key: Key::Own(zk::k_split()), pubs: vec![l("l1")?, l("l2")?, l("vc")?], proof: unhex(m.get("split").ok()?)?, err: "403 BAD_SPLIT" }))
}
fn check(jobs: &[Job]) -> R<()> {
    jobs.iter().find(|j| !j.ok()).map_or(Ok(()), |j| Err(j.err.into()))
}
impl Job {
    fn ok(&self) -> bool { match &self.key { Key::Own(k) => zk::verify(k, &self.pubs, &self.proof), Key::App(k) => run::verify(k, &self.pubs, &self.proof), Key::Sealed(s, k) => s.verify(*k, &self.pubs, &self.proof), Key::Cert(c) => c.0.cert_ok(&c.1, &c.2, c.3, c.4) } }
    /// Foreign programs bring their own keys, and a signature certificate is not a proof: both are checked alone.
    fn joins(&self) -> bool { matches!(self.key, Key::Own(_) | Key::Sealed(..)) }
    /// `None`: malformed, hence invalid
    fn check(&self) -> Option<batch::Check> { match &self.key { Key::Own(k) => batch::Check::plain(k, &self.pubs, &self.proof), Key::Sealed(s, k) => s.check(*k, &self.pubs, &self.proof), _ => None } }
    fn id(&self) -> Id {
        let mut h = Sha256::new();
        match &self.key {
            Key::Own(k) => { h.update([0]); h.update((*k as *const zk::Keys as usize).to_le_bytes()); }
            Key::Sealed(_, k) => h.update([3, *k as u8]),
            Key::App(k) => { h.update([1]); h.update(Sha256::digest(k)); }
            Key::Cert(c) => { h.update([2]); h.update(Sha256::digest(&c.1)); h.update(Sha256::digest(&c.2)); h.update((c.3 as u64).to_le_bytes()); h.update(c.4.to_le_bytes()); }
        }
        h.update((self.pubs.len() as u64).to_le_bytes());
        for p in &self.pubs { h.update(fr(*p)); }
        h.update(&self.proof);
        h.update(self.err);
        h.finalize().into()
    }
}
/// An accepted request as written to the log: only the fields needed to rebuild the state, in one form. The request itself may contain anything up to 64 KB.
/// Proofs are not verified when replaying the log, so they are not written; `CERT` carries its signatures and split proof, because those are checked again.
fn brief(m: &Msg) -> Option<Msg> {
    let verb = m.head.split(' ').next()?;
    let (keep, proofs): (&[&str], &[&str]) = match verb {
        "RUN" => {
            let c = run::Claimed::parse(m, m.head.strip_prefix("RUN zkp://net/")?.into()).ok()?;
            let r = Msg::new("RAN zkp://net/local").with("until", c.until.to_string()).with("marks", ids(&c.marks())).with("x", hex(&Sha256::digest(c.stmt())));
            return Some(match c.spends() { Some((e, _)) => r.with("exp", e.to_string()).with("once", ids(&c.once_marks())), None => r });
        }
        // the mark stays, the proof is not kept
        "PASS" => return Some(Msg::new("PASSED zkp://net/local").with("nf", fr(m.fr("nf").ok()?)).with("x", fr(zk::mix(event_x(m.get("event").ok()?), m.fr("vc").ok()?)))),
        "SPEND" => (&["nf", "vc", "zone", "now", "acc", "rcom", "key", "evsig"], &["proof", "rfresh"]),
        "BURN" => (&["z", "zone", "now", "acc", "rcom"], &["proof", "rfresh"]),
        "ROLL" => (&["acct", "old", "new", "r", "seq", "sigma", "now", "acc", "com", "rcom", "mode"], &["proof", "fresh", "rfresh"]),
        "CLAIM" => (&["acct", "old", "new", "seq", "sigma", "acc", "com"], &["proof", "fresh"]),
        "HEAD" => (&["pub", "kind", "gen", "count", "root", "pubsig"], &[]),
        "CERT" => (match m.get("kind").ok()? { // a field of another kind was not checked, so it is not taken
            "FINAL" => &["kind", "cert", "nf", "x", "zone"],
            "PAID" => &["kind", "cert", "nf", "l1", "l2", "vc", "split", "zone"],
            "HEAD" => &["kind", "cert", "pub", "list", "gen", "count", "root"],
            "CLAIM" => &["kind", "cert", "acct", "new", "seq", "sigma"],
            "BATCH" => &["kind", "cert", "leaf", "zone"],
            "ROLL" => &["kind", "cert", "acct", "new", "r", "seq", "sigma"],
            _ => return None,
        }, &[]),
        _ => return None,
    };
    let mut o = Msg::new(&format!("{verb} zkp://net/local"));
    for k in keep {
        let Ok(v) = m.get(k) else { continue };
        o = o.with(k, match *k { // "007" is also a number, and ",,a" is also a list
            "zone" | "now" | "seq" | "pub" | "gen" | "count" => num::<u64>(m, k).ok()?.to_string(),
            "z" | "sigma" => frs(&m.frs(k).ok()?),
            _ => v.into(),
        });
    }
    // instead of the event, which may be free text, its hash giving the same value
    if verb == "SPEND" { o = o.with("event", format!("pay|{}", fr(event_x(m.get("event").ok()?)))); }
    Some(proofs.iter().fold(o, |o, k| o.with(k, "00")))
}
/// A request that passed the gate decides on the proof at hand, and checks those waiting in line along with it. No proof is checked twice.
fn judge<'g>(g: &'g Gate, permit: &mut Option<Permit<'g>>, id: Id, j: &Arc<Job>) -> R<()> {
    loop {
        if let Some(v) = g.verdict(&id) { return Ok(v?); }
        if g.line.running(&id) { *permit = None; g.line.settle(&id); continue; } // no place at the gate is held while waiting
        if permit.is_none() { return Err(format!("503 BUSY {WORK}")); } // the one checking gave up, or the verdict was forgotten
        let Some(run) = g.line.lead(id, j, |k| g.verdict(k).is_some()) else { continue };
        let tell = |id: &Id, j: &Job, ok: bool| g.learn(*id, if ok { Ok(()) } else { Err(j.err) });
        if run.jobs.len() == 1 { tell(&id, j, j.ok()); continue; }
        let (mut whole, mut checks) = (vec![], vec![]);
        for (id, j) in &run.jobs { match j.check() { Some(c) => { whole.push((id, j)); checks.push(c); } None => tell(id, j, false) } }
        { let mut m = g.line.made.lock().unwrap(); *m = (m.0 + 1, m.1 + checks.len() as u64); }
        let all = batch::all_ok(&checks);
        g.line.done(all);
        for (id, j) in whole { tell(id, j, all || j.ok()); }
    }
}
/// Enters the gate; while waiting, its proof may join someone else's batch. Even if turned away it goes on with `None` when its verdict is ready or being computed.
fn admit<'g>(g: &'g Gate, level: u32, id: Id, j: &Arc<Job>) -> R<Option<Permit<'g>>> {
    let _w = (level >= WORK && j.joins()).then(|| g.line.join(id, level, j));
    g.enter(level).map(Some).or_else(|e| if g.verdict(&id).is_some() || g.line.running(&id) { Ok(None) } else { Err(e) })
}
/// Same result as `check`; a proof with a known verdict is not verified again, the rest go through the gate. So one stamp buys one verification.
fn check_gated(g: &Gate, level: &dyn Fn() -> u32, jobs: &[Arc<Job>]) -> R<()> {
    let (mut permit, mut have) = (None, None); // the stamp is read once: a second read would count it as used
    for j in jobs {
        let id = j.id();
        if g.verdict(&id).is_none() && permit.is_none() { permit = admit(g, *have.get_or_insert_with(level), id, j)?; }
        judge(g, &mut permit, id, j)?;
    }
    Ok(())
}
/// `serve` verifies proofs outside the lock. A request is processed twice: in `Plan` its proofs are only collected (`Ask`), then with `Done` from the start.
/// If the state changed in between, the requested proofs do not match and are verified again; the vote is always decided under the lock, against the current state.
enum Pre { Inline, Plan, Ask(Vec<Arc<Job>>), Done(Vec<Arc<Job>>) }

/// A set of 32-byte hex values; stored in binary (as text they took more than twice the space).
#[derive(Default)]
struct Marks(HashSet<Id>);
/// Only for output of `fr` or text that passed `unfr`.
fn bin(s: &str) -> Id { raw(s).expect("32 bytes") }
fn raw(s: &str) -> Option<Id> { (s.len() == 64).then(|| unhex(s))??.try_into().ok() }
impl Marks {
    fn insert(&mut self, s: &str) -> bool { self.0.insert(bin(s)) }
    fn remove(&mut self, s: &str) { self.0.remove(&bin(s)); }
    fn contains(&self, s: &str) -> bool { raw(s).is_some_and(|k| self.0.contains(&k)) }
}
fn again(kind: &str) -> bool { matches!(kind, "PAID" | "HEAD") }
/// Most values in a merged log line; lines do not grow without bound.
const PACK: usize = 256;

pub struct Relay {
    pre: Pre,
    id: usize, key: SigningKey, p: Arc<Params>, pub evil: bool,
    cur: HashMap<String, (u64, String)>,
    voted: HashMap<(String, u64), String>,
    /// Leaves of verified roots or roots with n-f approvals; they stay even if the root itself is dropped
    known: Marks, agreed: Marks,
    resv: Marks, finals: Marks,
    /// Leaves deleted from the list that can be listed again: payments and list roots
    gone: Marks,
    /// List roots whose leaves were checked: (closing?, root) -> right edge. When full the oldest is dropped; the client uploads it again.
    roots: HashMap<(Kind, String), (zk::Frontier, u32)>,
    /// Queues holding roots: one per publisher, and finally everyone's uploads. A root is deleted once no queue holds it.
    held: Vec<VecDeque<(Kind, String)>>, pub max_roots: usize,
    /// Uploaded roots only; deleted when the root is dropped
    loose: Marks,
    /// Replaying the log: every message in it was already verified and approved, so proofs and roots are not looked up again
    replay: bool, /** only while replaying: the side file of tree hashes */ tape: Option<Tape>, /** number of hashes taken from the side file at startup; 0: the log was hashed from scratch */ pub warm: usize, line: usize, /** line -> the short form to write in its place once its certificate is no longer needed */ slim: HashMap<usize, Box<str>>, pub gate: Arc<Gate>, settled: Marks,
    /// Lists it publishes: open, closed, approved roots
    lists: [List; 3],
    /// What it published at the latest beats, per list kind: (beat, window, length, root)
    ticks: [VecDeque<(u64, usize, usize, String)>; 3],
    /// (publisher, closing?, epoch, length) -> the only root it approved; for a beat, 0 instead of the length
    heads: HashMap<(usize, Kind, usize, usize), String>,
    spent: HashMap<Id, Fr>, // nf -> x; 0: burned
    /// Marks of general programs -> hash of the approved result; separate from payment records and deleted once `until` passes.
    runs: HashMap<Id, Id>, runs_by: BTreeMap<u64, Vec<Id>>, /** limit on marks; when full only `RUN` stops, payments go on */ pub max_runs: usize, /** after this many marks new results pay a fee */ pub free_runs: usize,
    /// Local epoch; only moves forward. The safety of deleting records does not depend on it being right (`advance`).
    epoch: u64,
    /// request epoch -> nf (false) and sigma (true) records added by requests showing that epoch
    dated: BTreeMap<u64, Vec<(bool, Id)>>,
    /// Limit on account steps (burst, refill time). Uses only the local clock; the safety of payments does not depend on it.
    pub rate: (u32, Duration), tokens: HashMap<String, (f64, Instant)>,
    /// Token issuing: key, account entitled to them (within the same request), how many were given in the epoch
    till: Arc<token::Till>, earned: Option<String>, granted: (u64, HashMap<String, u32>),
    log: Option<Arc<Log>>, dirty: bool,
    /// If set, the relay answers no request and returns this: its log may be behind (`witness.rs`).
    pub mute: Option<&'static str>,
    /// Joint signing key and its open nonces; memory only
    signer: Arc<crate::attest::Key>,
}
pub fn num<T: std::str::FromStr>(m: &Msg, k: &str) -> R<T> { m.get(k)?.parse().map_err(|_| format!("400 BAD {k}")) }
type R<T> = Result<T, String>;
fn ids(v: &[Id]) -> String { v.iter().map(|k| hex(k)).collect::<Vec<_>>().join(",") }
impl Relay {
    pub fn new(id: usize, key: SigningKey, p: Params) -> Self {
        p.check();
        let (n, p) = (p.n, Arc::new(p));
        let cur = p.genesis.iter().map(|(a, c)| (a.clone(), (0, c.clone()))).collect();
        Relay { mute: None, signer: Arc::new(crate::attest::Key::of(&key)), tape: None, warm: 0, till: Arc::new(token::Till::new(&key)), earned: None, granted: Default::default(), pre: Pre::Inline, id, key, p, evil: false, cur, voted: HashMap::new(), known: Marks([RESERVED, CLOSED].map(|k| bin(&fr(zk::anchor(k, zk::empty_root())))).into()), agreed: Marks::default(), resv: Marks::default(), finals: Marks::default(), gone: Marks::default(), roots: HashMap::new(), held: vec![VecDeque::new(); n + 1], loose: Marks::default(), replay: false, line: 0, slim: HashMap::new(), gate: Arc::new(Gate::new(std::thread::available_parallelism().map_or(2, |n| n.get() / 2).max(1))), max_roots: MAX_ROOTS,
                settled: Marks::default(), spent: HashMap::new(), epoch: 0, runs: HashMap::new(), runs_by: BTreeMap::new(), max_runs: 1 << 20, free_runs: 1 << 19, dated: BTreeMap::new(), lists: std::array::from_fn(|_| List { cur: zk::Frontier::new(), base: 0, all: VecDeque::new(), heads: vec![] }), ticks: Default::default(), heads: HashMap::new(), rate: RATE, tokens: HashMap::new(), log: None, dirty: false }
    }
    /// Replays the log from the start; cuts off an unfinished last message.
    pub fn open(id: usize, key: SigningKey, p: Params, path: &std::path::Path) -> std::io::Result<Self> { Self::open_with(id, key, p, path, 1 << 19) }
    /// `free`: number of free marks. Not enforced while replaying: approved results are not forgotten even if the limit is lowered later.
    pub fn open_with(id: usize, key: SigningKey, p: Params, path: &std::path::Path, free: usize) -> std::io::Result<Self> {
        let chain::Read { text, mut chain, good, mend } = chain::read(path)?;
        let (mut r, keep) = Relay::rebuilt(id, key, p, &text, free, path)?;
        // The new one does not take over before it is fully written.
        if let Some(keep) = keep {
            let tmp = path.with_extension("tmp");
            let f = write_lines(&tmp, &keep, chain.n)?;
            f.0.sync_all()?;
            chain = f.1;
            std::fs::rename(&tmp, path)?;
            sync_dir(path)?;
        } else if let Some(end) = mend {
            std::fs::OpenOptions::new().write(true).open(path)?.set_len(good)?;
            std::fs::OpenOptions::new().append(true).open(path)?.write_all(end.as_bytes())?;
        }
        let f = std::fs::OpenOptions::new().create(true).append(true).open(path)?;
        r.log = Some(Arc::new(Log { base: chain.n, f: Mutex::new((f, chain)), path: path.into(), st: Default::default(), cv: Condvar::new() }));
        r.replay = false;
        (r.rate, r.tokens) = (RATE, HashMap::new());
        Ok(r)
    }
    /// `replayed`, with the side file if there is one. If the side file does not fit, the state built is dropped entirely and the log is replayed without it: the result does not depend on the file.
    fn rebuilt<'a>(id: usize, key: SigningKey, p: Params, txt: &'a str, free: usize, path: &std::path::Path) -> std::io::Result<(Self, Option<Vec<Cow<'a, str>>>)> {
        let mut got = None;
        if let Some(t) = Tape::load(path) {
            got = Relay::replayed(id, key.clone(), p.clone(), txt, free, t).ok().filter(|x| x.0.tape.as_ref().unwrap().sound());
        }
        let mut x = match got { Some(x) => x, None => Relay::replayed(id, key, p, txt, free, Tape::empty())? };
        let t = x.0.tape.take().unwrap();
        x.0.warm = t.reused();
        t.save(path);
        Ok(x)
    }
    fn hash<T>(&mut self, g: impl FnOnce(&mut dyn FnMut(u64, &[Fr]) -> Fr) -> T) -> T {
        match &mut self.tape { Some(t) => g(&mut |d, x| t.h(d, x)), None => g(&mut zk::h) }
    }
    /// The state built by the log and, if it can be shortened, the lines that build the same state.
    fn replayed<'a>(id: usize, key: SigningKey, p: Params, txt: &'a str, free: usize, tape: Tape) -> std::io::Result<(Self, Option<Vec<Cow<'a, str>>>)> {
        let mut r = Relay::new(id, key, p);
        r.tape = Some(tape);
        r.free_runs = free;
        r.rate.0 = u32::MAX; // the steps in the log were already approved
        r.replay = true;
        let parts: Vec<_> = txt.split_terminator("\n\n").collect();
        for (i, part) in parts.iter().enumerate() {
            r.line = i;
            let bad = || std::io::Error::new(std::io::ErrorKind::InvalidData, "damaged relay log");
            let m = Msg::parse(&format!("{part}\n\n")).ok_or_else(bad)?;
            r.handle(&m);
            // every record must have changed the state; except SETs written by v0.25 and earlier
            if !std::mem::take(&mut r.dirty) && !m.head.starts_with("SET ") { return Err(bad()); }
        }
        // Votes from past epochs leave the file; certificates and proofs no longer needed are shortened.
        let live: HashSet<usize> = r.lists.iter().flat_map(|l| l.all.iter().map(|x| x.line)).collect();
        // Lines are shortened one by one and merged at once; an unchanged line points into `txt`. If the short form is not used, the certificate's own is left.
        let mut slim = std::mem::take(&mut r.slim);
        let keep = r.pack(parts.iter().enumerate().filter_map(|(i, part)| r.compact(i, part, &live, &mut slim)));
        let less = keep.len() < parts.len() || keep.iter().zip(&parts).any(|(a, b)| a != b);
        Ok((r, less.then_some(keep)))
    }
    /// Compacts the log file while the relay runs (for example after each `advance`). The result is as if the relay had been closed and
    /// reopened the moment the first part of the file was taken: a copy replays and shortens that part, and what was written later is appended as is. The long work holds no lock;
    /// writing stops only while the tail is appended. Returns (old size, new size, time writing stopped). On error the old file stays in place.
    pub fn tidy(r: &Mutex<Relay>) -> std::io::Result<(u64, u64, Duration)> { Relay::tidy_with(r, |_| ()) }
    /// `ready`: called once the new file is on disk, before it takes over; the relay keeps writing to the old file meanwhile.
    pub fn tidy_with(r: &Mutex<Relay>, ready: impl FnOnce(&std::path::Path)) -> std::io::Result<(u64, u64, Duration)> {
        use std::io::{Error, ErrorKind};
        let (l, id, key, p) = { let r = r.lock().unwrap(); (r.log.clone().ok_or(Error::other("no log file"))?, r.id, r.key.clone(), (*r.p).clone()) };
        if std::mem::replace(&mut l.st.lock().unwrap().tidying, true) { return Err(Error::new(ErrorKind::WouldBlock, "compaction already running")); }
        struct Free<'a>(&'a Log);
        impl Drop for Free<'_> { fn drop(&mut self) { self.0.st.lock().unwrap().tidying = false; } }
        let _free = Free(&l);
        // With no writer, the file consists of complete messages and is on disk.
        let (cut, at) = l.alone(|f| (f.0.metadata().map(|m| (m.len(), f.1.clone())), false))?;
        let differs = || Error::new(ErrorKind::InvalidData, "the relay log differs from what was written");
        let (mut txt, mut was) = (vec![], Chain::default());
        File::open(&l.path)?.take(cut).read_to_end(&mut txt)?;
        let txt = was.open(txt)?;
        if was != at { return Err(differs()); }
        let Some(keep) = Relay::rebuilt(id, key, p, &txt, usize::MAX, &l.path)?.1 else { return Ok((cut, cut, Duration::ZERO)) };
        let tmp = l.path.with_extension("tmp");
        let (f, mut now) = write_lines(&tmp, &keep, was.n)?;
        drop(keep);
        drop(txt);
        f.sync_all()?; // most of it reaches the disk here, not during the pause
        ready(&tmp);
        let mut new = std::fs::OpenOptions::new().append(true).open(&tmp)?;
        let (mut t, mut old) = (Instant::now(), 0);
        let size = l.alone(|f| {
            t = Instant::now();
            let mut tail = || -> std::io::Result<u64> {
                let mut o = File::open(&l.path)?;
                old = o.metadata()?.len();
                o.seek(SeekFrom::Start(cut))?;
                // The hashes of what was written later are chained to the earlier ones in the new file. The old chain must end where the writer remembers.
                let (mut b, mut out) = (vec![], String::new());
                o.read_to_end(&mut b)?;
                let b = was.open(b)?;
                if was != f.1 { return Err(differs()); }
                now.seal(&b, &mut out);
                new.write_all(out.as_bytes())?;
                new.sync_all()?;
                let n = new.metadata()?.len();
                std::fs::rename(&tmp, &l.path)?;
                Ok(n)
            };
            let n = match tail() { Ok(n) => n, Err(e) => return (Err(e), false) };
            *f = (new, now);
            // If the rename did not reach the disk, a crash may bring the old file back and lose the votes after it: the relay goes silent.
            let d = sync_dir(&l.path);
            let dead = d.is_err();
            (d.map(|_| n), dead)
        })?;
        Ok((old, size, t.elapsed()))
    }
    /// Merges permanent short lines; does not change the same input a second time.
    /// The place of spend and collection marks does not matter: they are never deleted and do not conflict across lines. The order of leaves, however, determines list roots:
    /// a new line starts when a line that reads or changes the lists (epoch, beat, live certificate, `HEAD`) comes in between.
    fn pack<'a>(&self, keep: impl Iterator<Item = Cow<'a, str>>) -> Vec<Cow<'a, str>> {
        const HEADS: [(&str, &[&str]); 3] = [("DONE", &["sigma"]), ("PASSED", &["nf", "x"]), ("LEAVES", &["of"])];
        /// Merged line: its kind, the number of records in it, its comma-separated columns
        enum Row<'a> { Line(Cow<'a, str>), Many(usize, usize, Vec<String>) }
        let (mut out, mut open): (Vec<Row>, [Option<usize>; 3]) = (vec![], [None; 3]);
        for line in keep {
            let verb = line.split(' ').next().unwrap_or("");
            let m = || Msg::parse(&format!("{line}\n\n")).unwrap();
            let slot = match verb {
                "DONE" if m().get("now").is_err() => Some((0, m())),
                "PASSED" => Some((1, m())),
                "LEAVES" => Some((2, m())),
                "OLD" => {
                    let m = m();
                    // the vote of the last step is replayed on top of the previous step: both stay
                    let last = m.get("acct").is_ok_and(|a| self.cur.get(a).is_none_or(|c| num::<u64>(&m, "seq").map_or(true, |s| s + 1 >= c.0)));
                    let plus = if again(m.get("kind").unwrap()) { "+" } else { "" };
                    let of: Vec<_> = m.get("on").unwrap().split(',').zip(m.get("leaves").unwrap().split(',')).filter(|x| !x.0.is_empty()).map(|(k, l)| format!("{k}{plus}:{l}")).collect();
                    if last { None } else if of.is_empty() { continue } else { Some((2, Msg::new("LEAVES zkp://net/local").with("of", of.join(",")))) }
                }
                _ => None,
            };
            let Some((s, m)) = slot else {
                if !matches!(verb, "DONE" | "SPEND" | "BURN" | "PASS" | "RUN" | "RAN" | "ROLL" | "CLAIM") { open[2] = None; }
                out.push(Row::Line(line));
                continue;
            };
            let cols: Vec<Vec<&str>> = HEADS[s].1.iter().map(|f| m.get(f).unwrap().split(',').collect()).collect();
            for i in 0..cols[0].len() {
                if let Some(Row::Many(_, PACK, full)) = open[s].map(|o| &mut out[o]) { full.iter_mut().for_each(|c| c.shrink_to_fit()); open[s] = None; }
                let at = *open[s].get_or_insert_with(|| { out.push(Row::Many(s, 0, vec![String::new(); cols.len()])); out.len() - 1 });
                let Row::Many(_, n, to) = &mut out[at] else { unreachable!() };
                for (to, c) in to.iter_mut().zip(&cols) { if *n > 0 { to.push(','); } to.push_str(c[i]); }
                *n += 1;
            }
        }
        out.into_iter().map(|x| match x {
            Row::Line(l) => l,
            Row::Many(s, _, cols) => HEADS[s].1.iter().zip(cols).fold(Msg::new(&format!("{} zkp://net/local", HEADS[s].0)), |m, (f, c)| m.with(f, c)).encode().trim_end().to_string().into(),
        }).collect()
    }
    /// Short form of a log line; None: the line is deleted. Short lines go through the same code and build the same state.
    fn compact<'a>(&self, i: usize, part: &'a str, live: &HashSet<usize>, slim: &mut HashMap<usize, Box<str>>) -> Option<Cow<'a, str>> {
        let short = |m: &Msg| Some(m.encode().trim_end().to_string().into());
        let m = Msg::parse(part)?;
        let dead = num::<u64>(&m, "now").is_ok_and(|n| self.dead(n));
        match m.head.split(' ').next().unwrap_or("") {
            "SPEND" | "BURN" | "DONE" if dead => None,
            "CERT" if !live.contains(&i) => Some(slim.remove(&i).map_or(part.into(), |s| String::from(s).into())),
            c @ ("ROLL" | "CLAIM") => {
                // If a newer certified step exists this vote is never looked at again; only its marks are needed
                let old = m.get("acct").ok().and_then(|a| self.cur.get(a)).is_some_and(|c| num::<u64>(&m, "seq").is_ok_and(|s| s < c.0));
                if !old { return Some(part.into()); }
                if c == "ROLL" && dead { return None; }
                let d = Msg::new("DONE zkp://net/local").with("sigma", m.get("sigma").ok()?);
                short(&if c == "ROLL" { d.with("now", m.get("now").ok()?) } else { d })
            }
            // even after the job expires, the mark of a spent note stays until the note's last week
            "RUN" | "RAN" if num::<u64>(&m, "until").is_ok_and(|u| self.over(u)) => {
                let (exp, once, x) = if m.get("marks").is_ok() { (num::<u64>(&m, "exp").ok()?, m.get("once").ok()?.to_string(), m.get("x").ok()?.to_string()) } else {
                    let c = run::Claimed::parse(&m, m.head.rsplit('/').next()?.into()).ok()?;
                    (c.spends()?.0, ids(&c.once_marks()), hex(&Sha256::digest(c.stmt())))
                };
                if self.over(exp) { return None; }
                short(&Msg::new("RAN zkp://net/local").with("until", exp.to_string()).with("marks", once).with("x", x))
            }
            "RUN" => { // the result's hash stays, proof and key are not kept
                short(&brief(&m)?)
            }
            "PASS" => short(&brief(&m)?),
            _ => Some(part.into()),
        }
    }
    /// From the log only: a shortened account step.
    fn done(&mut self, m: &Msg) -> R<Msg> {
        let now = num::<u64>(m, "now").ok();
        for g in m.frs("sigma")? { self.mark(fr(g), now); }
        self.dirty = true;
        Ok(Msg::new("200 OK"))
    }
    /// Without `now` (CLAIM) a mark is never deleted: an old payment certificate can always be listed again.
    fn mark(&mut self, g: String, now: Option<u64>) {
        if let Some(n) = now { self.dated.entry(n).or_default().push((true, bin(&g))); }
        self.settled.insert(&g);
    }
    /// From the log only: a certificate whose text was deleted.
    fn old_cert(&mut self, m: &Msg) -> R<Msg> {
        let kinds = m.get("on")?.split(',').filter(|x| !x.is_empty()).map(|x| x.parse::<Kind>().ok().filter(|k| *k <= ROOTS).ok_or("400 BAD on".to_string())).collect::<R<Vec<_>>>()?;
        let leaves = if kinds.is_empty() { vec![] } else { m.frs("leaves")? };
        if leaves.len() != kinds.len() { return Err("400 BAD on".into()); }
        let a = self.cert(m, (m.clone(), kinds.into_iter().zip(leaves).collect()));
        self.dirty = true;
        a
    }
    /// From the log only: leaves of old certificates that do not concern an account, in the order seen. `+`: can be listed again.
    fn old_leaves(&mut self, m: &Msg) -> R<Msg> {
        for x in m.get("of")?.split(',') {
            let (k, l) = x.split_once(':').ok_or("400 BAD of")?;
            let (k, again) = k.strip_suffix('+').map_or((k, false), |k| (k, true));
            let k = k.parse::<Kind>().ok().filter(|k| *k <= ROOTS).ok_or("400 BAD of")?;
            self.enlist(k, unfr(l).ok_or("400 BAD of")?, &Msg::new(""), again);
            self.trim(); // after each leaf, as with separate lines
        }
        self.dirty = true;
        Ok(Msg::new("200 OK"))
    }
    /// Deletes completely expired half windows before the last window.
    fn trim(&mut self) {
        let half = self.p.cap / 2;
        for (k, l) in self.lists.iter_mut().enumerate() {
            while l.base + half <= l.heads.len().saturating_sub(1) * half && l.all[half - 1].at + KEEP < self.epoch {
                for x in l.all.drain(..half) {
                    // The leaf stays known (another publisher may still list it), but its certificate is not kept.
                    if !x.again { continue; }
                    if k == ROOTS as usize { self.agreed.0.remove(&x.leaf); } else { self.finals.0.remove(&x.leaf); }
                    self.gone.0.insert(x.leaf);
                }
                l.base += half;
            }
        }
    }
    /// number of (certificates kept in lists, votes)
    pub fn stored(&self) -> (usize, usize) { (self.lists.iter().map(|l| l.all.len()).sum(), self.voted.len()) }
    /// No proof can be accepted any more for the slot of a record added by a request showing this epoch: the reservation was born in that epoch or
    /// earlier (proven), while every accepted request must prove a birth no earlier than `epoch - GRACE - LIFE`.
    fn dead(&self, now: u64) -> bool { now + GRACE + zk::LIFE < self.epoch }
    /// Called by the relay's operator (for example once a week). A wrong clock loses no money; a relay that moves early only rejects requests.
    pub fn advance(&mut self, to: u64) {
        assert!(to < zk::EPOCHS);
        if to <= self.epoch { return; }
        self.handle_epoch(to);
        self.dirty = false;
        let Some(l) = &self.log else { return };
        l.push(&Msg::new("EPOCH zkp://net/local").with("to", to.to_string()));
        let n = l.st.lock().unwrap().written;
        l.wait(n); // otherwise the epoch would go back on reopening and deleted entries would return from the file
    }
    /// The operator calls it at short intervals (for example every 6 hours, t = time / interval): lists are published even if they have not reached a grid length.
    /// Without it a new leaf would wait for days in a quiet network. A wrong clock only makes this publisher's list unusable.
    pub fn tick(&mut self, t: u64) {
        if t == 0 || t >= TICK as u64 || self.ticks.iter().flatten().any(|x| x.0 >= t) { return; }
        self.handle_tick(t);
        self.dirty = false;
        let Some(l) = &self.log else { return };
        l.push(&Msg::new("TICK zkp://net/local").with("to", t.to_string()));
        let n = l.st.lock().unwrap().written;
        l.wait(n); // otherwise a second root could be signed for the same beat after reopening
    }
    fn handle_tick(&mut self, t: u64) {
        for k in [RESERVED, CLOSED, ROOTS] {
            let l = &self.lists[k as usize];
            if l.cur.n == 0 { continue; }
            let (f, win) = (l.cur.clone(), l.heads.len() - 1);
            let root = fr(self.hash(|h| f.root_with(h)));
            let v = &mut self.ticks[k as usize];
            v.push_back((t, win, f.n, root.clone()));
            if v.len() > TICKS { v.pop_front(); }
            self.sure(k, &root);
            self.hold(self.id, (k, root), Some(f));
        }
        self.dirty = true;
    }
    fn handle_epoch(&mut self, to: u64) {
        self.epoch = to;
        while let Some((&n, _)) = self.dated.first_key_value() {
            if !self.dead(n) { break; }
            for (sigma, k) in self.dated.remove(&n).unwrap() { if sigma { self.settled.0.remove(&k); } else { self.spent.remove(&k); } }
        }
        while let Some((&u, _)) = self.runs_by.first_key_value() {
            if !self.over(u) { break; }
            for k in self.runs_by.remove(&u).unwrap() { self.runs.remove(&k); }
        }
        self.trim();
        self.dirty = true;
    }
    /// Expired result: no new approval is given and its marks are deleted. Both follow the same condition, so a deleted mark cannot be reused.
    fn over(&self, until: u64) -> bool { until.saturating_add(GRACE) < self.epoch }
    /// Result of a general program. Either all marks are written together or none.
    fn run_program(&mut self, m: &Msg) -> R<Msg> {
        let vk = m.get("vk")?;
        if vk.len() > 2 * run::MAX_VK { return Err("400 VK_TOO_LONG".into()); }
        let vk = unhex(vk).ok_or("400 BAD vk")?;
        let c = run::Claimed::parse(m, run::id(&vk))?;
        if m.head != format!("RUN zkp://net/{}", c.program) { return Err("400 WRONG_PROGRAM".into()); }
        let stmt = c.stmt();
        if self.evil { return self.ack(&stmt); }
        if !self.replay {
            if self.over(c.until) { return Err(format!("410 OLD_EPOCH {}", self.epoch)); }
            if c.until > self.epoch + run::MAX_AHEAD { return Err(format!("425 TOO_FAR {}", self.epoch + run::MAX_AHEAD)); }
        }
        let exp = c.spends().map(|s| s.0);
        if let Some(e) = exp {
            // if the note were forgotten before the job, it could be spent again
            if e < c.until { return Err("410 NOTE_EXPIRED".into()); }
            if !self.replay && e > self.epoch + run::MAX_AHEAD { return Err(format!("425 TOO_FAR {}", self.epoch + run::MAX_AHEAD)); }
            if !self.replay && !c.owned(m.get("own")?) { return Err("403 NOT_OWNER".into()); }
        }
        let proof = unhex(m.get("proof")?).ok_or("400 BAD proof")?;
        let mut jobs = vec![Job { key: Key::App(vk), pubs: c.public(), proof, err: "403 INVALID_PROOF" }];
        let new = c.marks().iter().chain(&c.once_marks()).filter(|k| !self.runs.contains_key(*k)).count();
        // no fee is asked for a mark already used: it gets 409 below and its money is not burned for nothing
        let x: Id = Sha256::digest(&stmt).into();
        let clash = c.marks().iter().chain(&c.once_marks()).any(|k| self.runs.get(k).is_some_and(|y| *y != x));
        if !self.replay && !clash && new > 0 {
            if self.runs.len() + new > self.max_runs { return Err("507 RUNS_FULL".into()); } // no fee is asked when there is no room
            if self.runs.len() + new > self.free_runs { jobs.splice(0..0, self.fee(m, &c)?); }
        }
        self.proofs(jobs)?;
        self.mark_run(c.until, c.marks(), exp.map(|e| (e, c.once_marks())), Sha256::digest(&stmt).into())?;
        self.ack(&stmt)
    }
    /// The payment carried by `RUN`: a `PAID` certificate with `q` approvals that opens the full fee and the invoice of exactly this result. A weak approval is enough: every copy of the slot
    /// is backed by locked funds (Theorem 1), and whoever pays two fees with one slot pays both. Signatures and split proof are checked outside the lock and through the work gate, like the other proof.
    fn fee(&self, m: &Msg, c: &run::Claimed) -> R<[Job; 2]> {
        let price = c.price(&self.p);
        let need = || format!("402 FEE {price}");
        let f = m.get("fee").ok().and_then(unhex).and_then(|b| String::from_utf8(b).ok()).and_then(|t| Msg::parse(&t)).ok_or_else(need)?;
        let (nf, l1, l2, vc, z, cert) = (f.fr("nf")?, f.fr("l1")?, f.fr("l2")?, f.fr("vc")?, num::<u64>(&f, "zone")? & self.p.all(), f.get("cert")?);
        if l1 != zk::share(c.fee_bill(), price, f.fr("blind")?) { return Err(need()); }
        if cert.len() > self.p.n * 140 { return Err("403 BAD_FEE".into()); }
        let sigs = Key::Cert(Box::new((self.p.clone(), spend_stmt(&fr(nf), &fr(zk::mix(zk::split(l1, l2), vc)), z), cert.into(), self.p.q, z)));
        Ok([Job { key: sigs, pubs: vec![], proof: vec![], err: "403 BAD_FEE" }, Job { key: Key::Own(zk::k_split()), pubs: vec![l1, l2, vc], proof: unhex(f.get("split")?).ok_or("400 BAD proof")?, err: "403 BAD_FEE" }])
    }
    fn mark_run(&mut self, until: u64, marks: Vec<Id>, once: Option<(u64, Vec<Id>)>, x: Id) -> R<()> {
        let (exp, once) = once.unwrap_or((until, vec![]));
        if once.iter().any(|k| self.runs.get(k).is_some_and(|y| *y != x)) { return Err("409 NOTE_SPENT".into()); }
        if marks.iter().any(|k| self.runs.get(k).is_some_and(|y| *y != x)) { return Err("409 ALREADY_USED".into()); }
        let new: Vec<_> = marks.into_iter().map(|k| (until, k)).chain(once.into_iter().map(|k| (exp, k))).filter(|(_, k)| !self.runs.contains_key(k)).collect();
        if new.is_empty() { return Ok(()); }
        if !self.replay && self.runs.len() + new.len() > self.max_runs { return Err("507 RUNS_FULL".into()); }
        for (u, k) in new { self.runs.insert(k, x); self.runs_by.entry(u).or_default().push(k); }
        self.dirty = true;
        Ok(())
    }
    /// From the log only: a RUN whose proof was deleted.
    fn ran(&mut self, m: &Msg) -> R<Msg> {
        let id = |s: &str| unhex(s).and_then(|b| Id::try_from(b).ok()).ok_or("400 BAD mark".to_string());
        let all = |k: &str| m.get(k)?.split(',').filter(|s| !s.is_empty()).map(id).collect::<R<Vec<_>>>();
        let once = if m.get("exp").is_ok() { Some((num(m, "exp")?, all("once")?)) } else { None };
        self.mark_run(num(m, "until")?, all("marks")?, once, id(m.get("x")?)?)?;
        Ok(Msg::new("200 OK"))
    }
    /// Number of program marks kept
    pub fn runs(&self) -> usize { self.runs.len() }
    pub fn epoch(&self) -> u64 { self.epoch }
    /// number of (nf, sigma and omega) records
    /// Hash of the permanent state, part by part: this is how two logs are checked to build the same relay.
    pub fn digest(&self) -> Vec<String> {
        let sum = |mut v: Vec<String>| { v.sort(); hex(&Sha256::digest(v.join("\n"))) };
        let set = |m: &Marks| sum(m.0.iter().map(|k| hex(k)).collect());
        let mut v: Vec<_> = [&self.known, &self.agreed, &self.resv, &self.finals, &self.gone, &self.settled].map(set).into();
        v.push(sum(self.spent.iter().map(|(k, x)| hex(k) + &fr(*x)).collect()));
        v.push(sum(self.dated.iter().flat_map(|(n, l)| l.iter().map(move |(s, k)| format!("{n} {s} {}", hex(k)))).collect()));
        v.push(sum(self.cur.iter().map(|x| format!("{x:?}")).chain(self.voted.iter().map(|x| format!("{x:?}"))).collect()));
        v.push(sum(self.heads.iter().map(|x| format!("{x:?}")).chain(self.runs.iter().map(|x| format!("{x:?}"))).collect()));
        v.push(format!("{} {:?}", self.epoch, self.lists.iter().map(|l| (l.base, l.cur.n, sum(l.heads.iter().enumerate().map(|x| format!("{x:?}")).collect()))).collect::<Vec<_>>()));
        v
    }
    pub fn records(&self) -> (usize, usize) { (self.spent.len(), self.settled.0.len()) }
    fn now(&self, m: &Msg) -> R<u64> {
        let n = num::<u64>(m, "now")?;
        if self.replay { return Ok(n); }
        // `n` is the sender's claim: an overflow here would panic under the relay's lock, and every later request would fail until a restart
        if n.saturating_add(GRACE) < self.epoch { return Err(format!("410 OLD_EPOCH {}", self.epoch)); }
        if n > self.epoch + 1 { return Err(format!("425 FUTURE_EPOCH {}", self.epoch)); }
        Ok(n)
    }
    pub fn handle(&mut self, m: &Msg) -> Msg {
        if let Some(e) = self.mute { return Msg::new(e); }
        let a = self.run(m);
        let t = self.save(m, &a);
        settle(a, t)
    }
    /// (messages written, messages synced to disk, number of syncs)
    pub fn durable(&self) -> Option<(u64, u64, u64)> { self.log.as_ref().map(|l| { let s = l.st.lock().unwrap(); (s.written, s.synced, s.syncs) }) }
    /// Number of the last record on disk; never decreases over the relay's lifetime.
    pub fn tip(&self) -> u64 { self.log.as_ref().map_or(0, |l| l.base + l.st.lock().unwrap().synced) }
    /// Same result as `handle`; hashing, proofs, signature checks and disk syncs are done outside the lock, and the relay answers others meanwhile.
    pub fn serve(r: &Mutex<Relay>, m: &Msg) -> Msg {
        if let Some(e) = r.lock().unwrap().mute { return Msg::new(e); }
        if m.head.starts_with("CERT ") { // signatures depend only on fixed keys
            let (p, g, e, till) = { let r = r.lock().unwrap(); (r.p.clone(), r.gate.clone(), r.epoch, r.till.clone()) };
            let id: Id = Sha256::digest(format!("{e}|{}", m.encode())).into(); // so that a deleted entry can be submitted again
            if g.verdict(&id).is_some() { return Msg::new("200 OK"); } // the same message was already accepted and on disk
            let level = till.level(&g, m, e);
            // The split proof of a payment certificate can be checked together with others; signatures are always checked here.
            let c = match split_job(m) {
                Some(j) => { let id = j.id(); admit(&g, level, id, &j).and_then(|mut permit| { let c = p.cert_parts(m, false, true)?; judge(&g, &mut permit, id, &j)?; Ok(c) }) }
                None => g.enter(level).and_then(|_permit| p.cert_leaf(m)),
            };
            if let Err(e) = &c { if e.starts_with("503 BUSY") { return Msg::new(e); } }
            let mut r = r.lock().unwrap();
            let a = c.and_then(|c| r.cert(m, c)).unwrap_or_else(|e| Msg::new(&e));
            let t = r.save(m, &a);
            drop(r);
            let a = settle(a, t);
            if a.head == "200 OK" { g.learn(id, Ok(())); }
            return a;
        }
        if m.head.starts_with("NONCE ") || m.head.starts_with("SEAL ") { // state does not change and nothing is logged; the curve operations are outside the lock
            let go = || {
                let (s, g, id) = { let r = r.lock().unwrap(); (r.p.seals.clone().ok_or("405 NO_SEALS")?, r.gate.clone(), r.signer.clone()) };
                let _permit = g.enter(g.once(m))?;
                if m.head.starts_with("NONCE ") {
                    let (n, r) = id.nonce();
                    return Ok(Msg::new("200 OK").with("id", hex(&n)).with("r", crate::attest::points(&r)));
                }
                let msg = r.lock().unwrap().certified(m)?;
                let n = unhex(m.get("id")?).and_then(|v| v.try_into().ok()).ok_or("400 BAD id")?;
                let part = id.sign(n, &s.ring, num(m, "who")?, &crate::attest::unpoints(m.get("r")?).ok_or("400 BAD r")?, msg).ok_or("409 NO_NONCE")?;
                Ok(Msg::new("200 OK").with("part", crate::attest::hex_scalar(part)))
            };
            return go().unwrap_or_else(|e: String| Msg::new(&e));
        }
        if !m.head.starts_with("SET ") {
            let run = |pre| { let mut r = r.lock().unwrap(); r.pre = pre; r.earned = None; let a = r.run(m); let t = r.save(m, &a); let give = r.may_grant(m); (a, t, std::mem::replace(&mut r.pre, Pre::Inline), give) };
            return match run(Pre::Plan) {
                (_, _, Pre::Ask(jobs), _) => {
                    let (g, till, e) = { let r = r.lock().unwrap(); (r.gate.clone(), r.till.clone(), r.epoch) };
                    match check_gated(&g, &|| till.level(&g, m, e), &jobs) {
                        Ok(()) => {
                            let (a, t, _, give) = run(Pre::Done(jobs));
                            let a = settle(a, t);
                            // the token is given after the step is written, outside the lock
                            if give && a.head.starts_with("200") { if let Some((z, pf)) = till.grant(m) { return a.with("eval", z).with("dleq", pf); } }
                            a
                        }
                        Err(e) => Msg::new(&e),
                    }
                }
                (a, t, ..) => settle(a, t),
            };
        }
        let go = || {
            let s = SetReq::parse(m)?;
            let (base, g) = { let r = r.lock().unwrap(); if !r.lists_on() { return Err("405 NO_LISTS".into()); } (r.set_base(&s)?, r.gate.clone()) };
            let permit = g.enter(g.once(m))?;
            let new = s.extend(base);
            drop(permit);
            let mut r = r.lock().unwrap();
            let a = r.set_add(&s, new)?;
            let t = r.save(m, &a);
            drop(r);
            Ok(settle(a, t))
        };
        go().unwrap_or_else(|e: String| Msg::new(&e))
    }
    /// Only unsigned answers that wrote nothing do not wait: errors, `DESCRIBE`, `FEED`, `SET`.
    fn save(&mut self, m: &Msg, a: &Msg) -> Ticket {
        let (l, new) = (self.log.as_ref()?, std::mem::take(&mut self.dirty));
        if new { l.push(brief(m).as_ref().unwrap_or(m)); }
        let free = !a.head.starts_with("200") || m.head.starts_with("DESCRIBE ") || m.head.starts_with("FEED ") || m.head.starts_with("SET ");
        if !new && free { return None; }
        Some((l.clone(), l.st.lock().unwrap().written))
    }
    fn run(&mut self, m: &Msg) -> Msg {
        let r = match m.head.split(' ').next().unwrap_or("") {
            "DESCRIBE" => Ok(Msg::new("200 OK").with("n", self.p.n.to_string()).with("f", self.p.f.to_string())
                .with("weak", self.p.q.to_string()).with("strong", self.p.strong().to_string()).with("slots", zk::SLOTS.to_string()).with("epoch", self.epoch.to_string()).with("system", "groth16-bn254")),
            "CERT" => self.p.clone().cert_parts(m, self.replay, false).and_then(|c| self.cert(m, c)),
            "SET" | "PUBLISH" | "FEED" | "HEAD" if !self.replay && !self.lists_on() => Err("405 NO_LISTS".into()),
            "SET" => SetReq::parse(m).and_then(|s| { let b = self.set_base(&s)?; self.set_add(&s, s.extend(b)) }),
            "PUBLISH" => self.publish(m),
            "FEED" => self.feed(m),
            "HEAD" => self.head(m),
            "EPOCH" if self.replay => num(m, "to").map(|t| { self.handle_epoch(t); Msg::new("200 OK") }), // from the network this is an unknown command
            "TICK" if self.replay => num(m, "to").map(|t| { self.handle_tick(t); Msg::new("200 OK") }),
            "DONE" if self.replay => self.done(m),
            "OLD" if self.replay => self.old_cert(m),
            "LEAVES" if self.replay => self.old_leaves(m),
            "SPEND" => self.spend(m),
            "BURN" => self.burn(m),
            "PASS" => self.pass(m),
            "PASSED" if self.replay => self.passed(m),
            "RUN" => self.run_program(m),
            "RAN" if self.replay => self.ran(m),
            "ROLL" => self.step(m, false),
            "CLAIM" => self.step(m, true),
            _ => Err("405 UNKNOWN_COMMAND".into()),
        };
        r.unwrap_or_else(|e| Msg::new(&e))
    }
    fn ack(&self, stmt: &str) -> R<Msg> {
        Ok(Msg::new("200 ACK").with("relay", self.id.to_string()).with("sig", hex(&self.key.sign(stmt.as_bytes()).to_bytes())))
    }
    /// No state may be changed before this call: in `Plan` the request stops here.
    fn proofs(&mut self, jobs: Vec<Job>) -> R<()> {
        if self.replay { return Ok(()); }
        match std::mem::replace(&mut self.pre, Pre::Inline) {
            Pre::Plan => { self.pre = Pre::Ask(jobs.into_iter().map(Arc::new).collect()); Err(String::new()) }
            Pre::Done(d) if d.iter().map(|j| &**j).eq(&jobs) => Ok(()),
            _ => check(&jobs),
        }
    }
    fn cert(&mut self, m: &Msg, (c, leaves): (Msg, Vec<(Kind, Fr)>)) -> R<Msg> {
        let kind = c.get("kind")?.to_string();
        if self.replay { // short form of the line: builds the same effect without signatures
            let (on, ls): (Vec<_>, Vec<_>) = leaves.iter().map(|(k, l)| (k.to_string(), *l)).unzip();
            let mut o = Msg::new("OLD zkp://net/local").with("kind", &kind).with("on", on.join(",")).with("leaves", frs(&ls));
            for f in ["acct", "new", "seq"] { if let Ok(v) = c.get(f) { o = o.with(f, v); } }
            self.slim.insert(self.line, o.encode().trim_end().into());
        }
        // A payment has no deadline, and a root is needed even in a list that has not grown for long. The others belong only to expired reservations.
        let again = again(&kind);
        for (k, l) in leaves { self.enlist(k, l, &c, again); }
        self.trim();
        if c.get("acct").is_ok() {
            let (a, seq) = (c.get("acct")?.to_string(), num(m, "seq")?);
            if self.cur.get(&a).is_none_or(|(s, _)| *s < seq) { 
                // The step number never goes back: steps before `seq` get no more votes, and their votes are not needed.
                let from = self.cur.get(&a).map_or(0, |c| c.0);
                for s in from..seq { self.voted.remove(&(a.clone(), s)); }
                self.cur.insert(a, (seq, c.get("new")?.into()));
                self.dirty = true;
            }
        }
        Ok(Msg::new("200 OK"))
    }
    fn enlist(&mut self, k: Kind, l: Fr, c: &Msg, again: bool) {
        let new = match k { ROOTS => self.agreed.insert(&fr(l)), CLOSED => self.finals.insert(&fr(l)), _ => self.resv.insert(&fr(l)) };
        if !new { return; }
        if again { self.gone.remove(&fr(l)); }
        if k == ROOTS { self.known.insert(&fr(l)); }
        self.dirty = true;
        self.list(k, l, c, again);
    }
    /// A network working only with signatures has no list; requests relying on one are refused too.
    fn lists_on(&self) -> bool { self.p.seals.as_ref().is_none_or(|s| s.lists) }
    /// Appends to its own published list; the order is the order in which certificates were seen.
    fn list(&mut self, closed: Kind, leaf: Fr, c: &Msg, again: bool) {
        if !self.lists_on() { return; }
        let (at, line) = (self.epoch, self.line);
        let (l, cap) = (&mut self.lists[closed as usize], self.p.cap);
        l.all.push_back(Item { leaf: bin(&fr(leaf)), cert: pack(&c.encode()), at, line, again });
        if l.heads.is_empty() { l.heads.push(vec![]); }
        // the next window starts with the second half of this one; its inner hashes are ready before the last leaf is added, so there is no mass hashing at the switch
        let tape = &mut self.tape;
        let h: &mut dyn FnMut(u64, &[Fr]) -> Fr = &mut |d, x| match tape { Some(t) => t.h(d, x), None => zk::h(d, x) };
        let next = (l.cur.n + 1 == cap).then(|| { let mut n = l.cur.later_half(cap / 2); n.push_with(leaf, h); n });
        l.cur.push_with(leaf, h);
        let mut out = vec![];
        if listed_at(closed, l.cur.n) {
            let root = fr(l.cur.root_with(h));
            l.heads.last_mut().unwrap().push((l.cur.n, root.clone()));
            out.push((root, l.cur.clone()));
        }
        if let Some(next) = next {
            l.cur = next;
            let root = fr(l.cur.root_with(h));
            l.heads.push(vec![(l.cur.n, root.clone())]);
            out.push((root, l.cur.clone()));
        }
        for (root, f) in out {
            self.sure(closed, &root);
            self.hold(self.id, (closed, root), Some(f));
        }
    }
    /// Root of the requested epoch, or of the latest; with `count`, the longest list of that epoch not exceeding it.
    fn publish(&self, m: &Msg) -> R<Msg> {
        let k = kind(m)?;
        if let Some(t) = num::<usize>(m, "gen").ok().and_then(|g| g.checked_sub(TICK)) { // TICK: the latest beat
            let (t, win, n, root) = self.ticks[k as usize].iter().rev().find(|x| t == 0 || x.0 == t as u64).ok_or("404 NO_TICK")?;
            let g = TICK + *t as usize;
            return Ok(self.ack(&head_stmt(self.id, k, g, *n, root))?.with("gen", g.to_string()).with("win", win.to_string()).with("count", n.to_string()).with("root", root.clone()));
        }
        let h = &self.lists[k as usize].heads;
        let last = h.len().checked_sub(1).ok_or("404 EMPTY_LIST")?;
        let g = if m.get("gen").is_ok() { num::<usize>(m, "gen")?.min(last) } else { last };
        let base = self.lists[k as usize].base;
        if g * (self.p.cap / 2) < base { return Err(format!("410 GONE {base}")); }
        let most = if m.get("count").is_ok() && num::<usize>(m, "gen")? == g { num::<usize>(m, "count")? } else { usize::MAX };
        let (n, root) = h[g].iter().rev().find(|x| x.0 <= most).ok_or("404 EMPTY_LIST")?;
        Ok(self.ack(&head_stmt(self.id, k, g, *n, root))?.with("gen", g.to_string()).with("count", n.to_string()).with("root", root.clone()))
    }
    fn feed(&self, m: &Msg) -> R<Msg> {
        let (l, from) = (&self.lists[kind(m)? as usize], num::<usize>(m, "from")?);
        let from = from.checked_sub(l.base).ok_or_else(|| format!("410 GONE {}", l.base))?;
        let (mut out, mut len) = (vec![], 0);
        let certs = match m.get("form")? { "LEAVES" => false, "CERTS" => true, _ => return Err("400 BAD form".into()) };
        for x in l.all.iter().skip(from).map(|x| if certs { hex(unpack(&x.cert).as_bytes()) } else { hex(&x.leaf) }) {
            if len > 0 && len + x.len() > 40_000 { break; }
            len += x.len();
            out.push(x);
        }
        Ok(Msg::new("200 OK").with("items", out.join(",")))
    }
    /// Only one root is approved for a publisher's list of a given length: a list made for one person cannot get n-f approvals.
    fn head(&mut self, m: &Msg) -> R<Msg> {
        let (j, k, n, root) = (num::<usize>(m, "pub")?, kind(m)?, num::<usize>(m, "count")?, fr(m.fr("root")?));
        let g = num::<usize>(m, "gen")?;
        let stmt = head_stmt(j, k, g, n, &root);
        let slot = (j, k, g, if g >= TICK { 0 } else { n }); // changing the length at a beat does not gain a second list
        if let Some(r) = self.heads.get(&slot) { 
            if *r != root { return Err("409 HEAD_CONFLICT".into()); }
            self.hold(j, (k, root), None); // if it was uploaded after a restart it is put under the quota again
            return self.ack(&stmt);
        }
        if !(listed_at(k, n) || g >= TICK && n > 0) || n > self.p.cap || !self.p.sig_ok(j, &stmt, m.get("pubsig")?) { return Err("403 BAD_HEAD".into()); }
        if !self.replay && self.roots.get(&(k, root.clone())).ok_or("412 UNKNOWN_ROOT")?.0.n != n { return Err("403 BAD_HEAD".into()); }
        if !self.replay { // a valid signature uses up the allowance: nobody else can exhaust the publisher's
            // Roots of the list of roots enter no other list, they only use quota-bound memory: their allowance is separate and wider.
            let (who, rate) = if k == ROOTS { (format!("top:{j}"), TOP_RATE) } else { (format!("pub:{j}"), HEAD_RATE) };
            let left = self.tokens(&who, rate)?;
            self.tokens.insert(who, (left - 1.0, Instant::now()));
        }
        self.sure(k, &root);
        self.hold(j, (k, root.clone()), None);
        self.heads.insert(slot, root);
        self.dirty = true;
        self.ack(&stmt)
    }
    /// Only leaves whose certificate was seen are accepted. Anyone may upload.
    fn set_base(&self, s: &SetReq) -> R<zk::Frontier> {
        let has = |v: &&String| match s.closed { CLOSED => self.finals.contains(v) || self.gone.contains(v), RESERVED => self.resv.contains(v), _ => self.known.contains(v) || self.loose.contains(v) };
        if let Some(u) = s.names.iter().find(|v| !has(v)) { return Err(format!("412 UNKNOWN_LEAF {u}")); }
        let f = match &s.base {
            None => zk::Frontier::new(),
            Some(b) => self.roots.get(&(s.closed, b.clone())).ok_or("412 UNKNOWN_BASE")?.0.clone(),
        };
        if f.n + s.leaves.len() > 1 << zk::DEPTH { return Err("400 SET_FULL".into()); }
        Ok(f)
    }
    fn set_add(&mut self, s: &SetReq, (root, f): (String, zk::Frontier)) -> R<Msg> {
        // Not logged: it is only a cache, and the client uploads again after a restart. Otherwise free SETs would fill the disk.
        if s.closed != ROOTS { self.loose.insert(&fr(zk::anchor(s.closed, unfr(&root).unwrap()))); }
        self.hold(self.p.n, (s.closed, root.clone()), Some(f));
        Ok(Msg::new("200 OK").with("root", root))
    }
    /// The leaves of this root were checked; it can enter the list of roots permanently.
    fn sure(&mut self, k: Kind, root: &str) { if k != ROOTS { let a = fr(self.hash(|h| zk::anchor_with(k, unfr(root).unwrap(), h))); self.known.insert(&a); } }
    /// Puts the root in the queue of `q` (without `f` the root must already be in memory) and drops the oldest above the quota.
    fn hold(&mut self, q: usize, k: (Kind, String), f: Option<zk::Frontier>) {
        if self.held[q].contains(&k) { return; }
        match (self.roots.get_mut(&k), f) {
            (Some(e), _) => e.1 += 1,
            (None, Some(f)) => { self.roots.insert(k.clone(), (f, 1)); }
            (None, None) => return,
        }
        self.held[q].push_back(k);
        let max = if q == self.p.n { self.max_roots } else { PUB_ROOTS };
        while self.held[q].len() > max {
            let k = self.held[q].pop_front().unwrap();
            let e = self.roots.get_mut(&k).unwrap();
            e.1 -= 1;
            if e.1 == 0 { self.roots.remove(&k); }
            if q == self.p.n && k.0 != ROOTS { self.loose.remove(&fr(zk::anchor(k.0, unfr(&k.1).unwrap()))); }
        }
    }
    fn root(&self, m: &Msg, field: &str, closed: Kind) -> R<Fr> {
        if !self.replay && !self.lists_on() { return Err("405 NO_LISTS".into()); }
        let r = m.fr(field)?;
        if r == zk::empty_root() { return Ok(r); } // empty list: no membership can be proven
        if self.replay || self.roots.contains_key(&(closed, fr(r))) { Ok(r) } else { Err("412 UNKNOWN_ROOT".into()) }
    }
    /// Is the root in the commitment in the shared list with root `acc`?
    fn fresh(m: &Msg, acc: Fr, k: Kind, com: Fr) -> R<Job> {
        let proof = unhex(m.get(if k == CLOSED { "fresh" } else { "rfresh" })?).ok_or("400 BAD proof")?;
        Ok(Job { key: Key::Own(zk::k_fresh()), pubs: vec![acc, (k as u64).into(), com], proof, err: "403 STALE_ROOT" })
    }
    fn main(m: &Msg, key: &'static zk::Keys, pubs: Vec<Fr>) -> R<Job> {
        Ok(Job { key: Key::Own(key), pubs, proof: unhex(m.get("proof")?).ok_or("400 BAD proof")?, err: "403 INVALID_PROOF" })
    }
    /// A request without a root is list-free. No proof is looked for when replaying the log.
    fn sealed(&self, m: &Msg, k: Shape, pubs: Vec<Fr>) -> R<Job> {
        let s = self.p.seals.clone().ok_or("400 MISSING acc")?;
        Ok(Job { key: Key::Sealed(s, k), pubs, proof: unhex(m.get("proof")?).ok_or("400 BAD proof")?, err: "403 INVALID_PROOF" })
    }
    /// A leaf for the joint signature: only one whose certificate this relay checked. A payment deleted from the list counts too, since payments do not expire.
    fn certified(&self, m: &Msg) -> R<Fr> {
        let (k, l) = (kind(m)?, m.fr("leaf")?);
        let n = fr(l);
        let ok = self.evil || match k { RESERVED => self.resv.contains(&n), CLOSED => self.finals.contains(&n) || self.gone.contains(&n), _ => return Err("400 BAD kind".into()) };
        if ok { Ok(crate::attest::message(k, l)) } else { Err("404 NOT_CERTIFIED".into()) }
    }
    fn spend(&mut self, m: &Msg) -> R<Msg> {
        let nf = m.fr("nf")?;
        let (e, vc) = (event_x(m.get("event")?), m.fr("vc")?);
        let x = zk::mix(e, vc); // the vote binds both the event and the hidden value
        if x.is_zero() { return Err("400 BAD event".into()); }
        let (n, zone) = (fr(nf), num::<u64>(m, "zone")?);
        let stmt = spend_stmt(&n, &fr(x), zone);
        if self.evil { return self.ack(&stmt); }
        if zone & !self.p.all() != 0 || zone >> self.id & 1 == 0 { return Err("421 NOT_IN_ZONE".into()); }
        let now = self.now(m)?;
        let jobs = if m.get("rcom").is_err() { vec![self.sealed(m, Shape::Spend, vec![nf, zone.into(), tag(m.get("key")?), vc, now.into()])?] } else {
        let (acc, root) = (self.root(m, "acc", ROOTS)?, m.fr("rcom")?);
        vec![Self::main(m, zk::k_spend(), vec![root, nf, zone.into(), tag(m.get("key")?), vc, now.into()])?, Self::fresh(m, acc, RESERVED, root)?] };
        self.proofs(jobs)?;
        if !once_ok(m.get("key")?, &stmt, m.get("evsig")?) { return Err("403 INVALID_EVENT_SIG".into()); }
        if let Some(x0) = self.spent.get(&bin(&n)) {
            if *x0 == x { return self.ack(&stmt); }
            return Err(if x0.is_zero() { "409 BURNED" } else { "409 STATE_FORKED" }.into());
        }
        self.dated.entry(now).or_default().push((false, bin(&n)));
        self.spent.insert(bin(&n), x);
        self.dirty = true;
        self.ack(&stmt)
    }
    /// Spending a received payment directly. The vote is the same text as for SPEND; a PAID certificate does not tell them apart. The `omega` mark is never deleted.
    /// Two copies collide in the same Z (K = 1); collision with CLAIM: `(n-f) + q - n = q - f > f` relays see both.
    fn pass(&mut self, m: &Msg) -> R<Msg> {
        let (o, vc, ev, zone) = (m.fr("nf")?, m.fr("vc")?, m.get("event")?, num::<u64>(m, "zone")?);
        if ev.strip_prefix("pay|").and_then(unfr).is_none() { return Err("400 BAD event".into()); }
        let (n, x) = (fr(o), zk::mix(event_x(ev), vc));
        let stmt = spend_stmt(&n, &fr(x), zone);
        if self.evil { return self.ack(&stmt); }
        if zone & !self.p.all() != 0 || zone >> self.id & 1 == 0 { return Err("421 NOT_IN_ZONE".into()); }
        if self.p.k(zone.count_ones() as usize) != 1 { return Err("403 ZONE_TOO_LARGE".into()); } // an unbacked second copy would pass
        let jobs = if m.get("com").is_err() { vec![self.sealed(m, Shape::Pass, vec![o, zone.into(), tag(m.get("key")?), vc])?] } else {
        let (acc, root) = (self.root(m, "acc", ROOTS)?, m.fr("com")?);
        vec![Self::main(m, zk::k_pass(), vec![root, o, zone.into(), tag(m.get("key")?), vc])?, Self::fresh(m, acc, CLOSED, root)?] };
        self.proofs(jobs)?;
        if !once_ok(m.get("key")?, &stmt, m.get("evsig")?) { return Err("403 INVALID_EVENT_SIG".into()); }
        if self.settled.contains(&n) { return Err("409 ALREADY_SETTLED".into()); }
        match self.spent.get(&bin(&n)) {
            Some(x0) if *x0 == x => (),
            Some(_) => return Err("409 STATE_FORKED".into()),
            None => { self.spent.insert(bin(&n), x); self.dirty = true; }
        }
        self.ack(&stmt)
    }
    /// From the log only: shortened PASSes.
    fn passed(&mut self, m: &Msg) -> R<Msg> {
        let (n, x) = (m.frs("nf")?, m.frs("x")?);
        if n.len() != x.len() { return Err("400 BAD x".into()); }
        for (n, x) in n.into_iter().zip(x) { self.spent.insert(bin(&fr(n)), x); }
        self.dirty = true;
        Ok(Msg::new("200 OK"))
    }
    /// Each value is voted on separately: a spent slot does not block burning the others. A refusal is returned as '-'.
    fn burn(&mut self, m: &Msg) -> R<Msg> {
        let (z, zone) = (m.frs("z")?, num::<u64>(m, "zone")?);
        if z.len() != zk::SLOTS { return Err("400 BAD z".into()); }
        let mut now = 0;
        if !self.evil {
            if zone & !self.p.all() != 0 || zone >> self.id & 1 == 0 { return Err("421 NOT_IN_ZONE".into()); }
            now = self.now(m)?;
            let mut p = vec![zone.into()];
            p.extend(&z);
            p.push(now.into());
            let jobs = if m.get("rcom").is_err() { vec![self.sealed(m, Shape::Burn, p)?] } else {
                let (acc, com) = (self.root(m, "acc", ROOTS)?, m.fr("rcom")?);
                p.insert(0, com);
                vec![Self::main(m, zk::k_burn(), p)?, Self::fresh(m, acc, RESERVED, com)?]
            };
            self.proofs(jobs)?;
        }
        let zero = Fr::zero();
        let sigs: Vec<_> = z.iter().map(|v| {
            let n = fr(*v);
            if !self.evil {
                if self.spent.get(&bin(&n)).is_some_and(|x| !x.is_zero()) { return "-".into(); }
                if self.spent.insert(bin(&n), zero).is_none() { self.dated.entry(now).or_default().push((false, bin(&n))); self.dirty = true; }
            }
            hex(&self.key.sign(spend_stmt(&n, &fr(zero), zone).as_bytes()).to_bytes())
        }).collect();
        // A batch signature only if all 8 values were burned: a batch signature c(s) means a burn vote c(s) for each value.
        let all = if sigs.iter().any(|s| s == "-") { "-".into() } else { hex(&self.key.sign(batch_stmt(&fr(zk::batch(&z)), zone).as_bytes()).to_bytes()) };
        Ok(Msg::new("200 ACK").with("relay", self.id.to_string()).with("sigs", sigs.join(",")).with("batch", all))
    }
    /// Allowance left for `a`, and a refusal if none. Account names are hex, so publisher names (`pub:j`) do not collide with them.
    fn tokens(&self, a: &str, rate: (u32, Duration)) -> R<f64> {
        let (max, each) = (rate.0 as f64, rate.1.as_secs_f64());
        let left = self.tokens.get(a).map_or(max, |(k, t)| (k + t.elapsed().as_secs_f64() / each).min(max));
        if left < 1.0 { Err(format!("429 WAIT {}", ((1.0 - left) * each).ceil())) } else { Ok(left) }
    }
    /// Once for a newly accepted `ROLL`; at most `TIMES` per account and epoch.
    fn may_grant(&mut self, m: &Msg) -> bool {
        let (Some(a), Ok(p)) = (self.earned.take(), num::<u64>(m, "tperiod")) else { return false };
        if m.fr("acct").map_or(true, |x| fr(x) != a) || p.abs_diff(self.epoch) > 1 || m.get("tblind").is_err() { return false; }
        if self.granted.0 != self.epoch { self.granted = (self.epoch, HashMap::new()); }
        let n = self.granted.1.entry(a).or_default();
        *n += 1;
        *n <= token::TIMES
    }
    /// A single account step; opening, renewal and exit cannot be told apart.
    /// CLAIM is a separate kind: it is visible that the account collects, but not which payments or how many.
    fn step(&mut self, m: &Msg, claim: bool) -> R<Msg> {
        let (af, old, new) = (m.fr("acct")?, m.fr("old")?, m.fr("new")?);
        let (a, r) = (fr(af), if claim { "-".into() } else { fr(m.fr("r")?) });
        let (seq, gf): (u64, Vec<Fr>) = (num(m, "seq")?, m.frs("sigma")?);
        let (g, gs) = (frs(&gf), gf.iter().map(|x| fr(*x)).collect::<Vec<_>>());
        // If the same mark appeared twice in one step, the same payment would be collected twice.
        if gs.len() != if claim { zk::CLAIMS } else { 1 } || gs.iter().collect::<HashSet<_>>().len() != gs.len() { return Err("400 BAD sigma".into()); }
        let stmt = step_stmt(&a, seq, &fr(new), &r, &g);
        if self.evil { return self.ack(&stmt); }
        let (s, c) = match self.cur.get(&a) { Some(c) => c.clone(), None if claim => (0, fr(Fr::zero())), None => return Err("404 UNKNOWN_ACCOUNT".into()) };
        let open = !self.cur.contains_key(&a);
        if let Some(v) = self.voted.get(&(a.clone(), seq)) { return if *v == stmt { self.ack(&stmt) } else { Err("409 STEP_CONFLICT".into()) }; }
        if seq != s + 1 || fr(old) != c { return Err(format!("409 STALE_STATE {s}")); }
        if gs.iter().any(|g| self.settled.contains(g) || self.spent.contains_key(&bin(g))) { return Err("409 ALREADY_SETTLED".into()); }
        let left = self.tokens(&a, self.rate)?;
        let now = if claim { 0 } else { self.now(m)? };
        let (d, f): (Fr, Fr) = (((self.p.q - self.p.f) as u64).into(), (self.p.f as u64).into());
        let jobs = if m.get("com").is_err() {
            vec![if claim { self.sealed(m, Shape::Claim, [vec![af, old, new, open.into(), self.p.fee.into()], gf].concat())? } else {
                let k = match m.get("mode")? { "BATCH" => Shape::RollBatch, "SLOTS" => Shape::RollSlots, _ => return Err("400 BAD mode".into()) };
                self.sealed(m, k, vec![af, old, new, m.fr("r")?, gf[0], d, f, now.into()])?
            }]
        } else {
        let acc = self.root(m, "acc", ROOTS)?;
        let root = m.fr("com")?;
        let (pubs, key) = if claim {
            ([vec![af, old, new, root, open.into(), self.p.fee.into()], gf].concat(), zk::k_claim())
        } else { (vec![af, old, new, m.fr("r")?, gf[0], m.fr("rcom")?, root, d, f, now.into()], match m.get("mode")? { "BATCH" => zk::k_roll_batch(), "SLOTS" => zk::k_roll_slots(), _ => return Err("400 BAD mode".into()) }) };
        let mut jobs = vec![Self::main(m, key, pubs)?, Self::fresh(m, acc, CLOSED, root)?];
        if !claim { jobs.push(Self::fresh(m, acc, RESERVED, m.fr("rcom")?)?); }
        jobs };
        self.proofs(jobs)?;
        // Only a valid proof uses up the allowance: nobody else can exhaust the victim's.
        self.tokens.insert(a.clone(), (left - 1.0, Instant::now()));
        // omegas (CLAIM) are not deleted: payments have no deadline
        for g in gs { self.mark(g, (!claim).then_some(now)); }
        if !claim { self.earned = Some(a.clone()); }
        self.voted.insert((a, seq), stmt.clone());
        self.dirty = true;
        self.ack(&stmt)
    }
}
