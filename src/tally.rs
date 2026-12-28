//! Counting sealed votes: the day's leader proposes a set, the relays agree on a single set in two phases (prepare, lock) and open only its sum;
//! anyone can check the transcript. The first leader is the job's opener; if it does not finish within `OWN` days, the turn passes to another opener or relay each day.
//!
//! *Nobody can be skipped.* A relay gives no share unless every vote in its own box (or a conflicting vote by the same person) is in the set. A certified vote is at
//! `n-2f` honest relays at least, and opening also takes at least `n-2f` honest relays; since `n > 3f`, the two meet.
//! *No single vote can be opened.* An honest relay gives its share only for a set locked by `n-f` relays; two different sets cannot both be locked (`tools/count.py`, Theorem 7 in the design document).
//! Since the set cannot be made smaller, the opened sum covers every certified vote. Each seal carries a proof bound to its own job (`seal::attest`).
use crate::{ballot::{self, Vote}, client::Net, relay::GRACE, node::{Job, Network, WEEK}, run, seal::{self, Part, Sealed}, wire::*};
use ark_bn254::Fr;
use ed25519_dalek::{Signer, SigningKey, VerifyingKey};
use std::{collections::{BTreeMap, HashMap, HashSet}, path::Path};
type R<T> = Result<T, String>;

/// Days during which only the job's opener may count
pub const OWN: u64 = 7;
/// Days since closing (the round) and that day's leader; `None` while the job is open.
/// Order: the openers in the network file, then the relays. In one full round at least `n-f` days belong to an honest relay.
pub fn turn(net: &Network, owner: &VerifyingKey, until: u64, day: u64) -> Option<(u64, VerifyingKey)> {
    let round = day.checked_sub(until.checked_add(1)?.checked_mul(WEEK)?)?;
    if round < OWN { return Some((round, *owner)); }
    let all: Vec<_> = net.openers.iter().chain(&net.p.keys).collect();
    Some((round, *all[(round - OWN) as usize % all.len()]))
}
pub fn extra_stmt(net: &str, c: &run::Claimed, round: u64) -> String { format!("zkp-extra-v2|{net}|{round}|{}", c.stmt()) }
/// The leader's request, and the relay's preparation (`PREP`) or lock (`LOCK`) signature; `ctx`: `open_stmt`
pub fn turn_stmt(verb: &str, ctx: &str, round: u64) -> String { format!("zkp-turn-v1|{verb}|{round}|{ctx}") }
pub fn vote_stmt(verb: &str, ctx: &str, round: u64) -> String { format!("zkp-agree-v1|{verb}|{round}|{ctx}") }
pub fn open_stmt(net: &str, program: &str, until: u64, scope: Fr, set: &str) -> String { format!("zkp-count-v1|{net}|{program}|{until}|{}|{set}", fr(scope)) }
/// Was the seal made with the right key, and does its proof belong to this result?
pub(crate) fn sealed(net: &Network, k: usize, c: &run::Claimed, proof: &str) -> Option<Sealed> {
    let keys = net.seal.as_ref()?.0.keys(k);
    let s = Sealed::read(&keys, &c.data[c.data.len().checked_sub(seal::width(k))?..])?;
    seal::attested(&c.stmt(), &keys, &s, &unhex(proof)?).then_some(s)
}
fn many<T: Sync, U: Send>(v: &[T], f: impl Fn(&T) -> U + Sync) -> Vec<U> {
    let n = v.len().div_ceil(std::thread::available_parallelism().map_or(4, |n| n.get())).max(1);
    std::thread::scope(|s| { let h: Vec<_> = v.chunks(n).map(|c| { let f = &f; s.spawn(move || c.iter().map(f).collect::<Vec<_>>()) }).collect(); h.into_iter().flat_map(|h| h.join().unwrap()).collect() })
}

/// Counting transcript: the set and the opening shares. Checked with only the network file and the job folder.
pub struct Record { pub votes: Vec<(usize, Vote)>, pub parts: Vec<Part> }
impl Record {
    pub fn text(&self, j: &Job) -> String {
        let mut t = format!("zkp-count-v1 {}\n", j.id);
        for (by, v) in &self.votes { t += &format!("V {by} {}\n", v.text()); }
        for p in &self.parts { t += &format!("P {}\n", p.text()); }
        t
    }
    pub fn parse(t: &str, j: &Job) -> R<Record> {
        let (h, rest) = t.split_once('\n').ok_or("transcript is empty")?;
        if h != format!("zkp-count-v1 {}", j.id) { return Err("the transcript is not for this job".into()); }
        let mut r = Record { votes: vec![], parts: vec![] };
        for l in rest.lines() {
            let bad = || "damaged transcript".to_string();
            match l.split(' ').collect::<Vec<_>>()[..] {
                ["V", by, v] => r.votes.push((by.parse().map_err(|_| bad())?, Vote::parse(&run::id(&j.vk), j.until, v).ok_or_else(bad)?)),
                ["P", p] => r.parts.push(Part::parse(p).ok_or_else(bad)?),
                _ => return Err(bad()),
            }
        }
        Ok(r)
    }
    pub fn set(&self) -> String { seal::set_id(&self.votes.iter().map(|v| v.1.c.stmt()).collect::<Vec<_>>()) }
    /// Checks every vote: of this job, proven, signed by a relay, and one per person.
    fn votes_ok(&self, net: &Network, j: &Job) -> R<Vec<Sealed>> {
        let mut seen = HashSet::new();
        if !self.votes.iter().all(|v| v.1.c.nul.iter().all(|n| seen.insert(*n))) { return Err("one person's vote was counted twice".into()); }
        many(&self.votes, |(by, v)| good(net, j, *by, v)).into_iter().collect::<Option<_>>().ok_or("the set contains an invalid vote".into())
    }
    /// Redoes the entire count. Returns votes per option.
    pub fn check(&self, net: &Network, j: &Job) -> R<Vec<usize>> {
        let k = j.l.tally.as_ref().ok_or("this job is not sealed")?.1;
        let s = Sealed::sum(k, &self.votes_ok(net, j)?);
        if self.votes.is_empty() { return Ok(vec![0; k]); }
        seal::tally(&net.seal.as_ref().ok_or(NO_KEY)?.0, &j.open_ctx(net, &self.set()), &s, &self.parts, self.votes.len())
    }
}
pub const NO_KEY: &str = "this network has no joint voting key: relays must create their deals with `zkp deal` and build the NET.seal file";
fn good(net: &Network, j: &Job, by: usize, v: &Vote) -> Option<Sealed> {
    let k = j.l.tally.as_ref()?.1;
    if !j.mine(&v.c) || by >= net.p.n || !net.p.sig_ok(by, &v.c.stmt(), &v.sig) || !run::verify(&j.vk, &v.c.public(), &unhex(&v.proof)?) { return None; }
    sealed(net, k, &v.c, &v.seal)
}
impl Job { pub(crate) fn open_ctx(&self, net: &Network, set: &str) -> String { open_stmt(&net.id, &run::id(&self.vk), self.until, self.scope(), set) } }

/// Counts, resumes where it stopped, or takes over an unfinished count; writes the transcript to `file`.
/// If any relay is locked to a set, only that set is proposed: a decision may have been made.
pub fn run(net: &Network, j: &Job, key: &SigningKey, file: &Path) -> R<(Record, Vec<(usize, String)>)> {
    let (k, permit) = (j.l.tally.as_ref().ok_or("this job is not sealed")?.1, j.permit.as_ref().ok_or("the job has no permit")?);
    let day = net.day();
    let (round, lead) = turn(net, &permit.opener, j.until, day).ok_or_else(|| ballot::still_open(net, j.until))?;
    if lead != key.verifying_key() {
        let mine = (1..WEEK * GRACE).find(|d| turn(net, &permit.opener, j.until, day + d).is_some_and(|t| t.1 == key.verifying_key()));
        return Err(format!("it is not your turn to count today: the first {OWN} days belong to the job's opener, then another opener or relay counts each day{}", mine.map_or(String::new(), |d| format!("; your turn is in {d} days"))));
    }
    let gr = &net.seal.as_ref().ok_or(NO_KEY)?.0;
    let (program, scope) = (run::id(&j.vk), j.scope());
    let ids: Vec<_> = (0..net.p.n).collect();
    let states = many(&ids, |i| ballot::locked(net, *i, &program, j.until, scope));
    let best = states.iter().filter_map(|s| s.as_ref().ok()?.as_ref()).max_by_key(|s| s.0);
    let old = if file.exists() { Some(Record::parse(&std::fs::read_to_string(file).map_err(|e| e.to_string())?, j)?) } else { None };
    let mut rec = match (best, old) {
        (Some(b), Some(r)) if r.set() == b.1 => r,
        (None, Some(r)) => r,
        (Some(b), _) => {
            // the box and extra votes of one of the locked relays rebuild the set
            let r = states.iter().enumerate().filter_map(|(i, s)| Some((i, s.as_ref().ok()?.as_ref().filter(|s| s.1 == b.1)?))).find_map(|(i, s)| {
                let mine = ballot::all(net, i, &program, j.until).ok()?.into_iter().filter(|v| j.mine(&v.c) && !s.4.contains(&hex(&ballot::id(&v.c))) && !s.3.iter().any(|e| ballot::clash(&e.1.c, &v.c))).map(|v| (i, v));
                let mut votes: Vec<_> = mine.chain(s.3.iter().cloned()).collect();
                votes.sort_by_key(|v| v.1.c.stmt());
                Some(Record { votes, parts: vec![] }).filter(|r| r.set() == b.1 && r.votes_ok(net, j).is_ok())
            }).ok_or("the set of the earlier count could not be rebuilt from the relays reachable now; try again later")?;
            save(file, &r.text(j))?;
            r
        }
        (None, None) => {
            let got = ballot::lists(net, &program, j.until);
            ballot::enough(net, j.until, &got)?;
            let mut by: BTreeMap<String, (usize, usize, Vote)> = BTreeMap::new();
            for (i, l) in got.into_iter().enumerate() { for v in l.unwrap_or_default() { by.entry(v.c.stmt()).or_insert((0, i, v)).0 += 1; } }
            let mut all: Vec<_> = by.into_values().collect();
            all.sort_by_key(|x| std::cmp::Reverse(x.0)); // of conflicting votes (the owner sent two different ones), the one at more relays
            let ok = many(&all, |(_, i, v)| good(net, j, *i, v).is_some());
            let (mut seen, mut votes) = (HashSet::new(), vec![]);
            for ((_, i, v), ok) in all.into_iter().zip(ok) { if ok && !v.c.nul.iter().any(|n| seen.contains(n)) { seen.extend(v.c.nul.iter().copied()); votes.push((i, v)); } }
            votes.sort_by_key(|v| v.1.c.stmt());
            let r = Record { votes, parts: vec![] };
            save(file, &r.text(j))?;
            r
        }
    };
    let s = Sealed::sum(k, &rec.votes_ok(net, j)?);
    if rec.votes.is_empty() { return Ok((rec, vec![])); }
    let set = rec.set();
    let ctx = j.open_ctx(net, &set);
    let auth = |t: &str| hex(&key.sign(t.as_bytes()).to_bytes());
    let boxes: HashMap<usize, Vec<Vote>> = ids.iter().copied().zip(many(&ids, |i| ballot::all(net, *i, &program, j.until))).filter_map(|(i, v)| Some((i, v.ok()?.into_iter().filter(|v| j.mine(&v.c)).collect()))).collect();
    let have: HashMap<usize, HashSet<String>> = boxes.iter().map(|(i, v)| (*i, v.iter().map(|v| v.c.stmt()).collect())).collect();
    // those in a relay's box but not in the set; the relay takes this into account only when it sees the set's certificate
    let inside: HashSet<String> = rec.votes.iter().map(|v| v.1.c.stmt()).collect();
    let drop: HashMap<usize, String> = boxes.iter().map(|(i, v)| (*i, v.iter().filter(|v| !inside.contains(&v.c.stmt())).map(|v| hex(&ballot::id(&v.c))).collect::<Vec<_>>().join(","))).collect();
    let fill = |i: usize| -> R<()> {
        for (by, v) in rec.votes.iter().filter(|v| !have.get(&i).is_some_and(|h| h.contains(&v.1.c.stmt()))) {
            let m = v.msg("EXTRA").with("vk", hex(&j.vk)).with("permit", permit.text()).with("by", by.to_string()).with("sig", &v.sig).with("auth", auth(&extra_stmt(&net.id, &v.c, round)));
            let a = net.call(i, &m).ok_or("no answer")?;
            if a.head != "200 OK" { return Err(a.head); }
        }
        Ok(())
    };
    // Sends a step to all relays; shows a relay its missing votes first.
    let step = |verb: &str, why: &str| -> Vec<R<Msg>> { many(&ids, |&i| {
        let say = || net.call(i, &Msg::new(&format!("{verb} zkp://net/{program}")).with("until", j.until.to_string()).with("scope", fr(scope)).with("set", &set).with("permit", permit.text()).with("why", why).with("drop", drop.get(&i).filter(|d| !d.is_empty()).map_or("-", |d| d)).with("auth", auth(&turn_stmt(verb, &ctx, round)))).ok_or("no answer".to_string());
        let mut a = say()?;
        // the first completes what is missing; if extra votes left from an earlier attempt do not fit, the relay deletes them and the second sends all again
        for _ in 0..2 { if a.head != "409 OTHER_SET" { break; } let _ = fill(i); a = say()?; }
        if a.head.starts_with("200") { Ok(a) } else { Err(a.head) }
    }) };
    let signed = |verb: &str, why: &str| -> R<String> {
        let got = step(verb, why);
        let ok: Vec<_> = got.iter().enumerate().filter_map(|(i, a)| a.as_ref().ok()?.get("sig").ok().filter(|s| net.p.sig_ok(i, &vote_stmt(verb, &ctx, round), s)).map(|s| format!("{i}={s}"))).collect();
        if ok.len() < net.p.strong() {
            // more than `f` relays hold votes that are not in this set: it can never pass on any day, so let the next attempt build a new one
            if best.is_none() && got.iter().filter(|a| a.as_ref().is_err_and(|e| e == "409 OTHER_SET")).count() > net.p.f { let _ = std::fs::remove_file(file); }
            return Err(format!("the relays did not agree on the set to count ({verb}, {} signatures, {} needed); try again today, otherwise the next in line continues. {}", ok.len(), net.p.strong(), got.iter().enumerate().filter_map(|(i, a)| a.as_ref().err().map(|e| format!("relay {i}: {e}"))).collect::<Vec<_>>().join("; ")));
        }
        Ok(format!("{round};{}", ok.join(",")))
    };
    let why = best.map_or("-".into(), |b| format!("{};{}", b.0, b.2));
    let prep = signed("PREP", &why)?;
    let lock = signed("LOCK", &prep)?;
    let (mut parts, mut silent) = (vec![], vec![]);
    for (i, a) in step("OPEN", &lock).into_iter().enumerate() {
        match a.and_then(|a| a.get("part").ok().and_then(Part::parse).filter(|p| p.i == i && p.ok(&ctx, gr, &s)).ok_or("wrong share".into())) { Ok(p) => parts.push(p), Err(e) => silent.push((i, e)) }
    }
    // shares received in an earlier attempt are valid too
    for p in rec.parts.drain(..) { if p.ok(&ctx, gr, &s) && !parts.iter().any(|q| q.i == p.i) { parts.push(p); } }
    parts.sort_by_key(|p| p.i);
    rec.parts = parts;
    save(file, &rec.text(j))?;
    Ok((rec, silent))
}
fn save(file: &Path, t: &str) -> R<()> {
    let tmp = file.with_extension("tmp");
    let go = || -> std::io::Result<()> { let mut f = std::fs::File::create(&tmp)?; std::io::Write::write_all(&mut f, t.as_bytes())?; f.sync_all()?; std::fs::rename(&tmp, file) };
    go().map_err(|e| format!("{}: {e}", file.display()))
}
