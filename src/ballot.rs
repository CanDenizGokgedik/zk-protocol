//! Ballot box: once a job closes, a relay gives the results it signed to anyone who asks; the counter combines the relays' signatures and builds the certificates itself.
//!
//! *Completeness.* A result with a certificate was signed by at least `n-2f` honest relays. If `n-f` relays answered, at least `n-3f >= 1` of those
//! are among them: even if `f` relays hide the vote, the counter sees it. If its signatures fall short, the counter says so instead of skipping it silently.
//! *Closing.* No result is given out before the `until` week ends: someone watching when a new vote arrives could link it to whoever is connected at that moment.
//! If the opener wants (`Job::live`), results are released in daily batches while the job runs: what arrives one day is visible the next; outsiders learn only the day.
//! After closing, a new result is accepted only with `f+1` relay signatures: at least one honest relay saw it in time.
use crate::{chain::{Book, NONE}, client::Net, gate::{MAX_WORK, WORK}, node::{Job, Network, WEEK}, relay::{num, Params, GRACE}, run::{self, Claimed}, seal::{self, Part, Sealed}, tally, wire::*, zk};
use ark_bn254::Fr;
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use sha2::{Digest, Sha256};
use std::{collections::{BTreeMap, HashMap, HashSet}, path::{Path, PathBuf}, sync::{atomic::{AtomicU64, Ordering::SeqCst}, Mutex}};
type R<T> = Result<T, String>;
type Id = [u8; 32];

/// Largest size of the box; when full, the relay signs no new results.
pub const FULL: usize = 256 << 20;
const PAGE: usize = 32 << 10;
/// Most results the counter reads from one relay: a malicious relay cannot return an endless list.
const MOST: usize = 100_000;

#[derive(Default)]
/// `items`: hash -> (opener, result, day of arrival since the network started)
struct Shelf { vk: String, items: BTreeMap<Id, (String, String, u64)>, /** scope (first value of the job's `data`) -> number of results */ count: HashMap<String, u64>, /** those who stored results for this program; the key's size is charged to each one's share */ whos: HashSet<String> }
impl Shelf { fn put(&mut self, k: Id, who: &str, item: String, day: u64) { *self.count.entry(scope(&item).into()).or_default() += 1; self.whos.insert(who.into()); self.items.insert(k, (who.into(), item, day)); } }
/// Name of a job: program, expiry, scope
type Name = (u64, String, String);
fn name(c: &Claimed) -> Name { (c.until, c.program.clone(), c.data.first().map_or(String::new(), |d| fr(*d))) }
/// A vote in the box. `seal`: the seal proof in a sealed job, the owner's signatures in a note-spending job, `-` otherwise.
#[derive(Clone, Debug, PartialEq)]
pub struct Vote { pub c: Claimed, pub proof: String, pub sig: String, pub seal: String }
impl Vote {
    pub fn text(&self) -> String { format!("{};{};{};{};{}", frs(&self.c.nul), frs(&self.c.data), self.proof, self.sig, self.seal) + &if self.c.once.is_empty() { String::new() } else { format!(";{}", frs(&self.c.once)) } }
    pub fn parse(program: &str, until: u64, item: &str) -> Option<Vote> {
        let v: Vec<_> = item.split(';').collect();
        let (nul, data, proof, sig, seal, once) = match v[..] { [n, d, p, s] => (n, d, p, s, "-", None), [n, d, p, s, e] => (n, d, p, s, e, None), [n, d, p, s, e, o] => (n, d, p, s, e, Some(o)), _ => return None };
        let m = Msg::new("").with("until", until.to_string()).with("nul", nul).with("data", data);
        let c = Claimed::parse(&match once { Some(o) => m.with("once", o), None => m }, program.into()).ok()?;
        if c.nul.is_empty() { return None; }
        Some(Vote { c, proof: proof.into(), sig: sig.into(), seal: seal.into() })
    }
    pub(crate) fn msg(&self, verb: &str) -> Msg { self.c.put(Msg::new(&format!("{verb} zkp://net/{}", self.c.program))).with("proof", &self.proof).with("seal", &self.seal) }
}
struct St { /** opened sealed jobs and their sets: the relay opens no other set */ fixed: HashMap<Name, String>, /** votes shown by the counter that are not in the box; kept in memory */ extra: HashMap<Name, Vec<(usize, Vote)>>, /** agreement on the set to count */ agree: HashMap<Name, Agree>, by: BTreeMap<u64, HashMap<String, Shelf>>, /** spent from the job opener's share */ used: HashMap<String, usize>, file: Book }
/// What the relay has signed about a job's set. Written to disk before signing; a restarted relay does not forget its word.
#[derive(Default, Clone)]
struct Agree { /** latest preparation: round and set */ prep: Option<(u64, String)>, lock: Option<Lock> }
/// Lock: round, set, that round's preparation certificate, and the votes of the set that are not in this box (`relay:vote`), so whoever takes over the count can rebuild the set
#[derive(Clone)]
struct Lock { round: u64, set: String, cert: String, extra: Vec<(usize, Vote)>, /** half-signed votes in the box but not in the set (their hashes) */ drop: String }
fn pack(v: &[(usize, Vote)]) -> String { if v.is_empty() { "-".into() } else { v.iter().map(|(i, v)| format!("{i}:{}", v.text())).collect::<Vec<_>>().join("|") } }
fn unpack(program: &str, until: u64, s: &str) -> Option<Vec<(usize, Vote)>> { s.split('|').filter(|x| *x != "-").map(|x| x.split_once(':').and_then(|(i, v)| Some((i.parse().ok()?, Vote::parse(program, until, v)?)))).collect() }
fn agree_lines(k: &Name, a: &Agree) -> String {
    let p = a.prep.as_ref().map_or(String::new(), |(r, s)| format!("P {} {} {} {r} {s}\n", k.0, k.1, k.2));
    p + &a.lock.as_ref().map_or(String::new(), |l| format!("L {} {} {} {} {} {} {} {}\n", k.0, k.1, k.2, l.round, l.set, l.cert, pack(&l.extra), l.drop))
}
pub struct Ballots { path: PathBuf, /** bytes one opener may fill */ pub share: usize, st: Mutex<St>, tip: AtomicU64 }
pub(crate) fn id(c: &Claimed) -> Id { Sha256::digest(c.stmt()).into() }
fn line(until: u64, program: &str, who: &str, item: &str, day: u64) -> String { format!("V {until} {program} {who} {item} {day}\n") }
/// `ask` value of jobs whose results are also given out while running (second value of `data`). It is part of the proof and of the signed head of the permit: neither user nor relay can change it.
/// It cannot occur by chance, so results of programs unaware of this layout are never released early.
pub fn live_tag() -> Fr { zk::to_field(b"zkp-live-v1") }
fn is_live(item: &str) -> bool { item.split(';').nth(1).and_then(|d| d.split(',').nth(1)).is_some_and(|d| d == fr(live_tag())) }
fn scope(item: &str) -> &str { item.split(';').nth(1).and_then(|d| d.split(',').next()).unwrap_or("") }
/// What a result costs from the share: its size on disk, but at least 256 bytes per mark, which also bounds the number of marks.
fn cost(line: &str, nul: usize) -> usize { line.len().max(256 * nul) }

/// Permit to open a job: an opener from the network file signs all fixed fields of the job (`head`) and the most results it may take.
#[derive(Clone, Debug, PartialEq)]
pub struct Permit { pub max: u64, pub head: usize, /** number of sealed options; 0: the job is not sealed */ pub seal: usize, pub opener: VerifyingKey, sig: String }
impl Permit {
    fn stmt(net: &str, program: &str, until: u64, head: &[Fr], max: u64, seal: usize) -> String { format!("zkp-permit-v2|{net}|{program}|{until}|{}|{max}|{seal}", frs(head)) }
    pub fn sign(net: &str, key: &SigningKey, program: &str, until: u64, head: &[Fr], max: u64, seal: usize) -> Permit {
        Permit { max, head: head.len(), seal, opener: key.verifying_key(), sig: hex(&key.sign(Self::stmt(net, program, until, head, max, seal).as_bytes()).to_bytes()) }
    }
    pub fn text(&self) -> String { format!("{};{};{};{};{}", self.max, self.head, self.seal, hex(self.opener.as_bytes()), self.sig) }
    pub fn parse(s: &str) -> Option<Permit> {
        let [max, head, seal, k, sig] = s.split(';').collect::<Vec<_>>()[..] else { return None };
        Some(Permit { max: max.parse().ok()?, head: head.parse().ok()?, seal: seal.parse().ok().filter(|k| *k <= seal::MAX)?, opener: VerifyingKey::from_bytes(&unhex(k)?.try_into().ok()?).ok()?, sig: sig.into() })
    }
    fn head_ok(&self, a: &Claimed, b: &Claimed) -> bool { a.data.len() == b.data.len() && a.data[..self.head] == b.data[..self.head] }
    /// Is the permit for this network and for results of this job?
    pub fn ok(&self, net: &Network, c: &Claimed) -> bool {
        let sig = || Some(Signature::from_bytes(&unhex(&self.sig)?.try_into().ok()?));
        self.head > 0 && self.head <= c.data.len() && net.openers.contains(&self.opener)
            && sig().is_some_and(|s| self.opener.verify_strict(Self::stmt(&net.id, &c.program, c.until, &c.data[..self.head], self.max, self.seal).as_bytes(), &s).is_ok())
    }
}
impl Ballots {
    /// Opens from the log; a damaged file is not opened. An unfinished last record is dropped: its signature was never given out, so its owner can submit it again.
    /// `openers`: number of openers sharing the box; if one fills its share, the others keep theirs.
    pub fn open(path: &Path, week: u64, openers: usize) -> R<Ballots> {
        let (file, t) = Book::open(path).map_err(|e| e.to_string())?;
        let (mut by, mut keys, mut fixed, mut agree): (BTreeMap<u64, HashMap<String, Shelf>>, HashMap<&str, &str>, HashMap<Name, String>, HashMap<Name, Agree>) = Default::default();
        for l in t.lines().filter(|l| !l.is_empty()) {
            match l.split(' ').collect::<Vec<_>>()[..] {
                [NONE] => {}
                ["K", p, vk] => { keys.insert(p, vk); }
                ["O", until, p, scope, set] => { fixed.insert((until.parse().map_err(|_| format!("{}: damaged line", path.display()))?, p.into(), scope.into()), set.into()); }
                [kind @ ("P" | "L"), until, p, scope, round, set, ref rest @ ..] => {
                    let bad = || format!("{}: damaged line", path.display());
                    let (until, round) = (until.parse().map_err(|_| bad())?, round.parse().map_err(|_| bad())?);
                    let a: &mut Agree = agree.entry((until, p.into(), scope.into())).or_default();
                    match (kind, rest) {
                        ("P", []) => a.prep = Some((round, set.into())),
                        ("L", [cert, extra, drop]) => a.lock = Some(Lock { round, set: set.into(), cert: cert.to_string(), extra: unpack(p, until, extra).ok_or_else(bad)?, drop: drop.to_string() }),
                        _ => return Err(bad()),
                    }
                }
                ["V", until, p, who, item, ref day @ ..] if day.len() < 2 => {
                    let bad = || format!("{}: damaged line", path.display());
                    let until = until.parse().map_err(|_| bad())?;
                    let c = Vote::parse(p, until, item).ok_or_else(bad)?.c;
                    let s = by.entry(until).or_default().entry(p.into()).or_default();
                    s.vk = keys.get(p).ok_or_else(bad)?.to_string();
                    s.put(id(&c), who, item.into(), day.first().map_or(Ok(0), |d| d.parse()).map_err(|_| bad())?);
                }
                _ => return Err(format!("{}: damaged line", path.display())),
            }
        }
        let b = Ballots { path: path.into(), share: FULL / openers.max(1), st: Mutex::new(St { fixed, extra: HashMap::new(), agree, by, used: HashMap::new(), file }), tip: AtomicU64::new(0) };
        b.prune(week)?;
        Ok(b)
    }
    /// Deletes expired jobs and rewrites the file.
    pub fn prune(&self, week: u64) -> R<()> { self.prune_with(week, |_| ()) }
    /// `ready`: called once the new file is written, before it takes over; meanwhile the box keeps accepting votes.
    pub fn prune_with(&self, week: u64, ready: impl FnOnce(&Path)) -> R<()> {
        let mut st = self.st.lock().unwrap();
        st.by.retain(|u, _| u.saturating_add(GRACE) >= week);
        st.fixed.retain(|k, _| k.0.saturating_add(GRACE) >= week);
        st.extra.retain(|k, _| k.0.saturating_add(GRACE) >= week);
        st.agree.retain(|k, _| k.0.saturating_add(GRACE) >= week);
        let (mut t, mut used): (Vec<String>, HashMap<String, usize>) = Default::default();
        for (u, ps) in &st.by { for (p, s) in ps {
            for w in &s.whos { *used.entry(w.clone()).or_default() += s.vk.len(); }
            let mut head = format!("K {p} {}\n", s.vk); // in the same record as the first vote: the record count must not exceed what is written
            for (who, i, day) in s.items.values() {
                let l = line(*u, p, who, i, *day);
                *used.entry(who.clone()).or_default() += cost(&l, i.split(';').next().map_or(0, |n| n.split(',').count()));
                t.push(std::mem::take(&mut head) + &l);
            }
        } }
        for ((u, p, scope), set) in &st.fixed { t.push(format!("O {u} {p} {scope} {set}\n")); }
        for (k, a) in &st.agree { t.push(agree_lines(k, a)); }
        let e = |e: std::io::Error| format!("{}: {e}", self.path.display());
        let tmp = st.file.begin(&t).map_err(e)?;
        st.used = used;
        self.tip.store(st.file.count(), SeqCst);
        drop(st);
        ready(&tmp);
        self.st.lock().unwrap().file.finish().map_err(e)
    }
    /// Number of the last record on disk
    pub fn tip(&self) -> u64 { self.tip.load(SeqCst) }
    pub fn has(&self, c: &Claimed) -> bool { self.st.lock().unwrap().by.get(&c.until).and_then(|p| p.get(&c.program)).is_some_and(|s| s.items.contains_key(&id(c))) }
    /// Is there room for a new result: the job's own limit and its opener's share.
    pub fn room(&self, c: &Claimed, p: Option<&Permit>) -> R<()> {
        let st = self.st.lock().unwrap();
        let n = c.data.first().and_then(|d| st.by.get(&c.until)?.get(&c.program)?.count.get(&fr(*d)).copied()).unwrap_or(0);
        if p.is_some_and(|p| n >= p.max) { return Err("507 JOB_FULL".into()); }
        if st.used.get(&who(p)).is_some_and(|u| *u >= self.share) { return Err("507 RUNS_FULL".into()); }
        Ok(())
    }
    /// Work a new result must carry in a network without an opener list: 0 while half the box is empty, then one more bit per tenth.
    /// Never exceeds `MAX_WORK`: a client does no more than that.
    pub fn toll(&self) -> u32 {
        let used = self.st.lock().unwrap().used.get("-").copied().unwrap_or(0);
        let tenth = (used as u128 * 10 / self.share.max(1) as u128).min(10) as u32;
        if tenth < 5 { 0 } else { (WORK + tenth - 5).min(MAX_WORK) }
    }
    /// Returns once on disk; only then is the signature sent.
    pub fn add(&self, c: &Claimed, vk: &str, proof: &str, sig: &str, seal: &str, p: Option<&Permit>, day: u64) -> R<()> {
        let who = who(p);
        let mut st = self.st.lock().unwrap();
        if st.fixed.contains_key(&name(c)) && !st.by.get(&c.until).and_then(|p| p.get(&c.program)).is_some_and(|s| s.items.contains_key(&id(c))) { return Err("vote for a job already counted".into()); }
        let s = st.by.entry(c.until).or_default().entry(c.program.clone()).or_default();
        if s.items.contains_key(&id(c)) { return Ok(()); }
        let item = Vote { c: c.clone(), proof: proof.into(), sig: sig.into(), seal: seal.into() }.text();
        let mut t = line(c.until, &c.program, &who, &item, day);
        let price = cost(&t, c.nul.len()) + if s.whos.contains(&who) { 0 } else { vk.len() };
        if s.vk.is_empty() { s.vk = vk.into(); t = format!("K {} {vk}\n{t}", c.program); }
        let r = st.file.add(&t);
        if let Err(e) = r { let s = st.by.get_mut(&c.until).unwrap(); if s[&c.program].items.is_empty() { s.remove(&c.program); } return Err(e.to_string()); }
        self.tip.store(st.file.count(), SeqCst);
        *st.used.entry(who.clone()).or_default() += price;
        st.by.get_mut(&c.until).unwrap().get_mut(&c.program).unwrap().put(id(c), &who, item, day);
        Ok(())
    }
    /// `RESULTS zkp://net/<program>`: a page of results in hash order. The order does not reveal when votes arrived.
    /// While running, only live jobs give results, and only those from before today; otherwise `425 OPEN`.
    pub fn page(&self, m: &Msg, week: u64, day: u64) -> R<Msg> {
        let program = m.head.strip_prefix("RESULTS zkp://net/").ok_or("400 BAD_HEAD")?;
        let until: u64 = num(m, "until")?;
        let open = self::after(until, week);
        if open.is_err() && week > until { open.clone()?; }
        let after = match m.get("after") { Ok(a) => Some(unhex(a).and_then(|a| Id::try_from(a).ok()).ok_or("400 BAD after")?), Err(_) => None };
        let st = self.st.lock().unwrap();
        let mut a = Msg::new("200 OK");
        let Some(s) = st.by.get(&until).and_then(|p| p.get(program)) else { return open.map(|_| a) };
        let show = |x: &(String, String, u64)| open.is_ok() || (x.2 < day && is_live(&x.1));
        if open.is_err() && !s.items.values().any(show) { return Err("425 OPEN".into()); }
        let (mut size, mut k) = (0, 0);
        let from = after.map_or(std::ops::Bound::Unbounded, std::ops::Bound::Excluded);
        for (_, (_, i, _)) in s.items.range((from, std::ops::Bound::Unbounded)).filter(|x| show(x.1)) {
            if size > PAGE { a = a.with("more", "1"); break; }
            size += i.len();
            a = a.with(&format!("r{k:04}"), i);
            k += 1;
        }
        Ok(a.with("vk", &s.vk))
    }
    /// `EXTRA`: the counter shows this relay a vote missing from its box. The vote is not stored or signed, only used in the sum.
    /// It must carry a relay's signature: it cannot be made up alone after closing.
    pub fn extra(&self, net: &Network, m: &Msg, day: u64) -> R<Msg> {
        let (p, c) = (permit(m)?, Claimed::parse(m, m.head.strip_prefix("EXTRA zkp://net/").ok_or("400 BAD_HEAD")?.into())?);
        after(c.until, day / WEEK)?;
        let (round, lead) = tally::turn(net, &p.opener, c.until, day).ok_or("425 OPEN")?;
        if c.nul.is_empty() || p.seal == 0 || !p.ok(net, &c) || !signed(&lead, &tally::extra_stmt(&net.id, &c, round), m) { return Err("403 NO_PERMIT".into()); }
        let v = Vote { c, proof: m.get("proof")?.into(), sig: m.get("sig")?.into(), seal: m.get("seal")?.into() };
        {
            let st = self.st.lock().unwrap();
            let e = st.extra.get(&name(&v.c)).map_or(&[][..], |e| e);
            if e.iter().any(|x| x.1.c == v.c) { return Ok(Msg::new("200 OK")); }
            if e.iter().any(|x| clash(&x.1.c, &v.c)) { return Err("409 CONFLICT".into()); }
            // memory limit: extra votes over all of an opener's jobs may take as much as its share of the box
            if st.extra.values().flatten().map(|x| x.1.text().len()).sum::<usize>() > self.share { return Err("507 RUNS_FULL".into()); }
        }
        let (by, vk) = (num::<usize>(m, "by")?, unhex(m.get("vk")?).ok_or("400 BAD vk")?);
        if by >= net.p.n || !net.p.sig_ok(by, &v.c.stmt(), &v.sig) || run::id(&vk) != v.c.program || tally::sealed(net, p.seal, &v.c, &v.seal).is_none() || !unhex(&v.proof).is_some_and(|x| run::verify(&vk, &v.c.public(), &x)) { return Err("403 BAD_VOTE".into()); }
        let mut st = self.st.lock().unwrap();
        let e = st.extra.entry(name(&v.c)).or_default();
        if !e.iter().any(|x| clash(&x.1.c, &v.c)) { e.push((by, v)); }
        Ok(Msg::new("200 OK"))
    }
    /// Agreement on the set to count, and the share that opens the sum. The set is the votes in the box (except those conflicting with shown extra votes) plus the extra votes; it must equal
    /// the requested set, so a relay never signs away a vote in its box. Every step reaches the disk before the signature.
    /// `PREP`: preparation signature for the set of the day's leader; one set per day. A locked relay moves to another set only with a preparation certificate no older than its lock.
    /// `LOCK`: a relay that sees `n-f` preparation signatures locks. `OPEN`: `n-f` lock signatures make the decision final; only then is the share given, so
    /// shares cannot be obtained for two different sets (`tools/count.py`). Anyone may ask for the share of a decided set.
    pub fn agree(&self, net: &Network, me: Option<&seal::Secret>, sign: &SigningKey, m: &Msg, day: u64) -> R<Msg> {
        let (verb, program) = m.head.split_once(" zkp://net/").ok_or("400 BAD_HEAD")?;
        let (p, until, set, scope) = (permit(m)?, num(m, "until")?, m.get("set")?, m.fr("scope")?);
        after(until, day / WEEK)?;
        let me = me.ok_or("405 NO_SEAL_KEY")?;
        let ctx = tally::open_stmt(&net.id, program, until, scope, set);
        let (round, lead) = tally::turn(net, &p.opener, until, day).ok_or("425 OPEN")?;
        if p.seal == 0 || verb != "OPEN" && !signed(&lead, &tally::turn_stmt(verb, &ctx, round), m) { return Err("403 NO_PERMIT".into()); }
        // "round;signatures"
        let cert = |k: &str, kind: &str| -> Option<(u64, String)> { let (r, c) = m.get(k).ok()?.split_once(';')?; let r = r.parse().ok()?; (c.len() <= net.p.n * 140 && net.p.cert_ok(&tally::vote_stmt(kind, &ctx, r), c, net.p.strong(), net.p.all())).then(|| (r, c.into())) };
        let why = match verb { "OPEN" => { cert("why", "LOCK").ok_or("403 NOT_DECIDED")?; None } _ => cert("why", "PREP") };
        let key: Name = (until, program.into(), fr(scope));
        // A certified set contains every certified vote: `n-2f` honest relays compared it with their own box. A half-signed vote no longer keeps this relay out.
        let drop = if verb == "OPEN" || why.is_some() { m.get("drop").unwrap_or("-") } else { "-" };
        let dropped: HashSet<&str> = drop.split(',').collect();
        let look = |st: &St| -> (Vec<Vote>, usize, Vec<(usize, Vote)>) {
            // extra votes of the locked set survive a restart
            let extra = st.agree.get(&key).and_then(|a| a.lock.as_ref()).filter(|l| l.set == set).map(|l| l.extra.clone()).or_else(|| st.extra.get(&key).cloned()).unwrap_or_default();
            let mine: Vec<_> = st.by.get(&until).and_then(|p| p.get(program)).map_or(vec![], |s| s.items.iter().filter(|(k, i)| self::scope(&i.1) == key.2 && !dropped.contains(&hex(*k)[..])).map(|(_, i)| Vote::parse(program, until, &i.1).unwrap()).collect());
            let n = mine.len();
            (mine.into_iter().filter(|v| !extra.iter().any(|e| clash(&e.1.c, &v.c))).chain(extra.iter().map(|e| e.1.clone())).collect(), n, extra)
        };
        let (votes, had, extra) = look(&self.st.lock().unwrap());
        if votes.is_empty() { return Err("409 OTHER_SET".into()); }
        if votes.iter().any(|v| v.seal == "-" || !p.head_ok(&v.c, &votes[0].c)) || !p.ok(net, &votes[0].c) { return Err("403 NO_PERMIT".into()); }
        if seal::set_id(&votes.iter().map(|v| v.c.stmt()).collect::<Vec<_>>()) != set { self.st.lock().unwrap().extra.remove(&key); return Err("409 OTHER_SET".into()); }
        {
            let mut st = self.st.lock().unwrap();
            if look(&st).1 != had { return Err("409 OTHER_SET".into()); }
            if st.fixed.get(&key).is_some_and(|x| x != set) { return Err("409 ALREADY_OPENED".into()); }
            let mut a = st.agree.get(&key).cloned().unwrap_or_default();
            let last = a.prep.as_ref().map_or(0, |x| x.0).max(a.lock.as_ref().map_or(0, |l| l.round));
            if verb != "OPEN" && round < last { return Err("409 OLD_ROUND".into()); } // the clock was set back
            let line = match verb {
                "PREP" => {
                    if a.prep.as_ref().is_some_and(|x| x.0 == round && x.1 != set) { return Err("409 ROUND_USED".into()); }
                    if a.lock.as_ref().is_some_and(|l| l.set != set && !why.as_ref().is_some_and(|w| w.0 >= l.round && w.0 < round)) { return Err("409 LOCKED".into()); }
                    let new = Some((round, set.to_string()));
                    if a.prep == new { String::new() } else { a.prep = new; agree_lines(&key, &Agree { lock: None, ..a.clone() }) }
                }
                "LOCK" => {
                    let (r, cert) = why.filter(|w| w.0 == round).ok_or("403 NOT_PREPARED")?;
                    if a.lock.as_ref().is_some_and(|l| l.round == r) { String::new() } else { a.lock = Some(Lock { round: r, set: set.into(), cert, extra, drop: drop.chars().filter(|c| c.is_ascii_hexdigit() || ",-".contains(*c)).collect() }); agree_lines(&key, &Agree { prep: None, ..a.clone() }) }
                }
                _ if st.fixed.contains_key(&key) => String::new(),
                _ => format!("O {until} {program} {} {set}\n", key.2),
            };
            if !line.is_empty() { st.file.add(&line).map_err(|_| "500 STORAGE")?; self.tip.store(st.file.count(), SeqCst); }
            if verb == "OPEN" { st.fixed.insert(key, set.into()); } else { st.agree.insert(key, a); return Ok(Msg::new("200 ACK").with("round", round.to_string()).with("sig", hex(&sign.sign(tally::vote_stmt(verb, &ctx, round).as_bytes()).to_bytes()))); }
        }
        let keys = net.seal.as_ref().ok_or("405 NO_SEAL_KEY")?.0.keys(p.seal);
        let s = votes.iter().map(|v| Sealed::read(&keys, &v.c.data[v.c.data.len().checked_sub(seal::width(p.seal))?..])).collect::<Option<Vec<_>>>().ok_or("403 BAD_SEAL")?;
        let part: Part = me.open(&ctx, &Sealed::sum(p.seal, &s));
        Ok(Msg::new("200 OK").with("part", part.text()))
    }
    /// `STATE`: this relay's lock and the extra votes of the locked set (page by page). Votes are public after closing anyway; anyone may ask.
    pub fn state(&self, m: &Msg, week: u64) -> R<Msg> {
        let (until, from) = (num(m, "until")?, num::<usize>(m, "from")?);
        after(until, week)?;
        let key: Name = (until, m.head.strip_prefix("STATE zkp://net/").ok_or("400 BAD_HEAD")?.into(), fr(m.fr("scope")?));
        let st = self.st.lock().unwrap();
        let Some(l) = st.agree.get(&key).and_then(|a| a.lock.as_ref()) else { return Ok(Msg::new("200 OK")) };
        let (mut a, mut size) = (Msg::new("200 OK").with("round", l.round.to_string()).with("set", &l.set).with("cert", &l.cert).with("drop", &l.drop), 0);
        for (k, x) in l.extra.iter().skip(from).enumerate() {
            if size > PAGE { a = a.with("more", "1"); break; }
            let t = pack(std::slice::from_ref(x));
            size += t.len();
            a = a.with(&format!("r{k:04}"), t);
        }
        Ok(a)
    }
}
fn permit(m: &Msg) -> R<Permit> { m.get("permit").ok().and_then(Permit::parse).ok_or("403 NO_PERMIT".into()) }
fn signed(k: &VerifyingKey, stmt: &str, m: &Msg) -> bool { m.get("auth").ok().and_then(unhex).and_then(|b| b.try_into().ok()).is_some_and(|b| k.verify_strict(stmt.as_bytes(), &Signature::from_bytes(&b)).is_ok()) }
pub(crate) fn clash(a: &Claimed, b: &Claimed) -> bool { a.nul.iter().any(|n| b.nul.contains(n)) }
/// Results are given only after closing and within the retention period.
fn after(until: u64, week: u64) -> R<()> { if week <= until { Err("425 OPEN".into()) } else if until.saturating_add(GRACE) < week { Err("410 GONE".into()) } else { Ok(()) } }
fn who(p: Option<&Permit>) -> String { p.map_or("-".into(), |p| hex(p.opener.as_bytes())) }
/// A result arriving after closing must show that at least one honest relay saw it in time.
pub fn in_time(p: &Params, c: &Claimed, m: &Msg) -> bool { m.get("cert").is_ok_and(|x| p.cert_ok(&c.stmt(), x, p.f + 1, p.all())) }

/// A relay's whole list; a single line with a bad signature makes it untrusted and counts as no answer.
pub(crate) fn all(net: &Network, i: usize, program: &str, until: u64) -> R<Vec<Vote>> {
    let (mut out, mut after): (Vec<_>, Option<Id>) = (vec![], None);
    loop {
        let mut m = Msg::new(&format!("RESULTS zkp://net/{program}")).with("until", until.to_string());
        if let Some(a) = after { m = m.with("after", hex(&a)); }
        let r = net.call(i, &m).ok_or("no answer")?;
        if r.head != "200 OK" { return Err(r.head); }
        for (_, v) in r.f.iter().filter(|(k, _)| k.starts_with('r')) {
            let x = Vote::parse(program, until, v).ok_or("damaged line")?;
            if after.is_some_and(|a| id(&x.c) <= a) || !net.p.sig_ok(i, &x.c.stmt(), &x.sig) { return Err("damaged line".into()); }
            after = Some(id(&x.c));
            out.push(x);
        }
        if out.len() > MOST { return Err("list too long".into()); }
        if r.get("more").is_err() { return Ok(out); }
        if !r.f.keys().any(|k| k.starts_with('r')) { return Err("damaged page".into()); }
    }
}
pub(crate) fn lists(net: &Network, program: &str, until: u64) -> Vec<R<Vec<Vote>>> { std::thread::scope(|s| { let h: Vec<_> = (0..net.p.n).map(|i| s.spawn(move || all(net, i, program, until))).collect(); h.into_iter().map(|h| h.join().unwrap()).collect() }) }
pub(crate) fn still_open(net: &Network, until: u64) -> String { format!("the job is still open; results are released when it closes, in {} days", (net.start + (until + 1) * WEEK).saturating_sub(crate::web::today())) }
/// Asks for the lock: `(round, set, certificate, extra votes, dropped votes)`; a lock whose certificate fails is ignored.
pub(crate) type Locked = (u64, String, String, Vec<(usize, Vote)>, HashSet<String>);
pub(crate) fn locked(net: &Network, i: usize, program: &str, until: u64, scope: Fr) -> R<Option<Locked>> {
    let (mut out, mut moved): (Option<Locked>, usize) = (None, 0);
    loop {
        let from = out.as_ref().map_or(0, |o| o.3.len());
        let r = net.call(i, &Msg::new(&format!("STATE zkp://net/{program}")).with("until", until.to_string()).with("scope", fr(scope)).with("from", from.to_string())).ok_or("no answer")?;
        if r.head != "200 OK" { return Err(r.head); }
        let Ok(set) = r.get("set") else { return Ok(None) };
        let (round, cert) = (num::<u64>(&r, "round")?, r.get("cert")?);
        if out.as_ref().is_some_and(|o| o.0 != round || o.1 != set) { out = None; moved += 1; if moved > 3 { return Err("the lock keeps changing".into()); } continue; } // locked to another set meanwhile: start over
        if out.is_none() && !net.p.cert_ok(&tally::vote_stmt("PREP", &tally::open_stmt(&net.id, program, until, scope, set), round), cert, net.p.strong(), net.p.all()) { return Err("forged lock".into()); }
        let o = out.get_or_insert_with(|| (round, set.into(), cert.into(), vec![], r.get("drop").unwrap_or("-").split(',').map(String::from).collect()));
        for (_, v) in r.f.iter().filter(|(k, _)| k.starts_with('r') && k.as_str() != "round") { o.3.extend(unpack(program, until, v).ok_or("damaged line")?); }
        if o.3.len() > MOST { return Err("list too long".into()); }
        if r.get("more").is_err() { return Ok(out); }
        if o.3.len() == from { return Err("damaged page".into()); }
    }
}
/// Explains why fewer than `n-f` relays answered: some votes might be missing.
pub(crate) fn enough(net: &Network, until: u64, got: &[R<Vec<Vote>>]) -> R<Vec<(usize, String)>> {
    let silent: Vec<_> = got.iter().enumerate().filter_map(|(i, g)| g.as_ref().err().map(|e| (i, e.clone()))).collect();
    if net.p.n - silent.len() >= net.p.strong() { return Ok(silent); }
    let said = |x: &str| silent.iter().filter(|s| s.1 == x).count() > net.p.f;
    if said("425 OPEN") { return Err(still_open(net, until)); }
    if said("410 GONE") { return Err("the retention period of the results has passed; you can still count the certificates you hold".into()); }
    Err(format!("not enough relays answered, some votes might be missing: {}", silent.iter().map(|(i, e)| format!("relay {i}: {e}")).collect::<Vec<_>>().join("; ")))
}
/// Collected results. `half`: results with a valid proof but too few signatures; `silent`: relays that did not answer correctly, and why.
pub struct Count { pub docs: Vec<Msg>, pub half: usize, pub silent: Vec<(usize, String)> }
/// Collects all certificates of the job from the relays; voters need not send anything.
pub fn count(net: &Network, j: &Job) -> R<Count> {
    let program = run::id(&j.vk);
    let got = lists(net, &program, j.until);
    let early = j.live && net.week() <= j.until;
    let mut silent = enough(net, j.until, &got).map_err(|e| if early && e.starts_with("the job is still open") { "not enough relays have results to give yet; in this job, results that arrive one day are released the next".into() } else { e })?;
    if early { for s in &mut silent { if s.1 == "425 OPEN" { s.1 = "nothing to give yet".into(); } } }
    let mut by: BTreeMap<Id, (Claimed, String, String, BTreeMap<usize, String>)> = BTreeMap::new();
    for (i, g) in got.into_iter().enumerate() { for Vote { c, proof, sig, seal } in g.into_iter().flatten() { by.entry(id(&c)).or_insert_with(|| (c, proof, seal, BTreeMap::new())).3.insert(i, sig); } }
    let (mut docs, mut half) = (vec![], 0);
    for (c, proof, own, mut sigs) in by.into_values() {
        let cert = |s: &BTreeMap<usize, String>| s.iter().map(|(i, s)| format!("{i}={s}")).collect::<Vec<_>>().join(",");
        let put = |head: String, s: &BTreeMap<usize, String>| c.put(Msg::new(&head)).with("cert", cert(s));
        if !j.mine(&c) { continue; } // another job opened with the same key
        // complete missing signatures: the vote was in time, it just did not reach some relays
        if sigs.len() > net.p.f && sigs.len() < net.p.strong() {
            let m = put(format!("RUN zkp://net/{program}"), &sigs).with("vk", hex(&j.vk)).with("proof", &proof).with("own", &own);
            let m = match &j.permit { Some(p) => m.with("permit", p.text()), None => m };
            let rest: Vec<_> = (0..net.p.n).filter(|i| !sigs.contains_key(i)).collect();
            sigs.extend(crate::client::collect(net, &net.p, &rest, &m, &c.stmt()).0);
        }
        if sigs.len() >= net.p.strong() { docs.push(put("RESULT zkp://net/run".into(), &sigs).with("program", &program)); }
        else if unhex(&proof).is_some_and(|p| run::verify(&j.vk, &c.public(), &p)) { half += 1; }
    }
    Ok(Count { docs, half, silent })
}
