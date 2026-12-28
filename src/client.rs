use crate::attest::{self, BurnSealed, ClaimSealed, PassSealed, RollSealed, Seal, Seals, Session, SpendSealed};
use crate::{run, token::{Desk, Token}, gate::*, relay::*, wire::*, zk};
use ark_bn254::Fr;
use ark_ff::UniformRand;
use ed25519_dalek::{Signer, SigningKey};
use rand::rngs::OsRng;
use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

/// Access to a relay: TCP or in-process.
pub trait Net: Sync { fn call(&self, i: usize, m: &Msg) -> Option<Msg>; }

/// If the relay is full, adds the work it asks for and retries; no relay can demand more than `MAX_WORK`.
pub fn ask(net: &dyn Net, i: usize, m: &Msg) -> Option<Msg> {
    let mut r = net.call(i, m)?;
    for _ in 0..3 {
        let Some(need) = r.head.strip_prefix("503 BUSY ").and_then(|n| n.parse::<u32>().ok()) else { break };
        r = net.call(i, &stamp(m.clone(), need.clamp(WORK, MAX_WORK)))?;
    }
    Some(r)
}
/// Asks all at once; collects the valid signatures.
pub fn collect(net: &dyn Net, p: &Params, to: &[usize], m: &Msg, stmt: &str) -> (Vec<(usize, String)>, Vec<Msg>) {
    let rs: Vec<_> = std::thread::scope(|s| {
        let hs: Vec<_> = to.iter().map(|&i| s.spawn(move || (i, ask(net, i, m)))).collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let (mut ok, mut bad) = (vec![], vec![]);
    for (i, r) in rs {
        let Some(r) = r else { continue };
        match r.get("sig") { Ok(s) if p.sig_ok(i, stmt, s) => ok.push((i, s.into())), _ => bad.push(r) }
    }
    (ok, bad)
}
/// Asks all at once; uploads the list to a relay that lacks it and retries. `on(number of approvals)` is called right after each valid approval,
/// so the application does not wait for slow relays; the function itself returns once all have answered.
pub fn collect_set(net: &dyn Net, p: &Params, to: &[usize], m: &Msg, stmt: &str, sets: &[Set], on: &mut dyn FnMut(usize)) -> (Vec<(usize, String)>, Vec<Msg>) {
    let (mut ok, mut bad, ms) = (vec![], vec![], OnceLock::new());
    std::thread::scope(|s| {
        let (tx, rx) = std::sync::mpsc::channel();
        for &i in to {
            let (tx, ms) = (tx.clone(), &ms);
            s.spawn(move || {
                let mut r = ask(net, i, m);
                if r.as_ref().map_or(false, |r| r.head == "412 UNKNOWN_ROOT") {
                    for ms in ms.get_or_init(|| sets.iter().map(Set::msgs).collect::<Vec<_>>()) { Set::send(ms, net, i); }
                    r = ask(net, i, m);
                }
                let _ = tx.send((i, r));
            });
        }
        drop(tx);
        for (i, r) in rx {
            let Some(r) = r else { continue };
            match r.get("sig") { Ok(s) if p.sig_ok(i, stmt, s) => { ok.push((i, s.into())); on(ok.len()); } _ => bad.push(r) }
        }
    });
    (ok, bad)
}
/// Longest rest of new collateral. Chosen with `tools/rest.py`: longer gains little.
pub const REST: std::time::Duration = std::time::Duration::from_secs(6 * 3600);
/// Has `f+1` relays sign the leaf jointly. A relay that is silent, refuses, or gives a bad nonce or wrong share is eliminated and the rest start over;
/// each round eliminates at least one, so it takes at most `n-f` rounds. The order is random: picking near relays would leak the location.
pub fn joint_seal(net: &dyn Net, p: &Params, s: &Seals, k: Kind, leaf: Fr) -> Result<Seal, Fail> {
    let (msg, mut left, mut why) = (attest::message(k, leaf), (0..p.n).collect::<Vec<_>>(), vec![]);
    rand::seq::SliceRandom::shuffle(&mut left[..], &mut OsRng);
    let all = |who: &[usize], m: &(dyn Fn(usize) -> Msg + Sync)| -> Vec<Option<Msg>> { std::thread::scope(|t| { let h: Vec<_> = who.iter().map(|&i| t.spawn(move || ask(net, i, &m(i)))).collect(); h.into_iter().map(|h| h.join().unwrap()).collect() }) };
    while left.len() >= s.ring.need as usize {
        let who = left[..s.ring.need as usize].to_vec();
        let mut out = vec![];
        let ns: Vec<_> = all(&who, &|_| Msg::new("NONCE zkp://net/seal")).into_iter().zip(&who).filter_map(|(a, &i)| {
            let r = a.as_ref().and_then(|a| Some((a.get("id").ok()?.to_string(), attest::unpoints(a.get("r").ok()?)?)));
            if r.is_none() { out.push(i); why.extend(a); }
            Some((i, r?))
        }).collect();
        if out.is_empty() {
            let se = Session::new(ns.iter().map(|(i, r)| (*i, s.ring.keys[*i], r.1)).collect(), msg);
            let id = |i: usize| ns.iter().find(|x| x.0 == i).unwrap().1 .0.clone();
            let m = Msg::new("SEAL zkp://net/seal").with("kind", name(k)).with("leaf", fr(leaf)).with("who", mask(&who).to_string()).with("r", attest::points(&se.r));
            let mut parts = vec![];
            for (a, &i) in all(&who, &|i| m.clone().with("id", id(i))).into_iter().zip(&who) {
                match a.as_ref().and_then(|a| attest::unhex_scalar(a.get("part").ok()?)).filter(|x| se.check(i, *x)) { Some(x) => parts.push((i, x)), None => { out.push(i); why.extend(a); } }
            }
            if let Some(x) = se.finish(&parts) { return Ok(x); }
        }
        left.retain(|i| !out.contains(i));
    }
    Err(Fail(why))
}
/// Ordered anonymity list. The messages are computed only if the relay does not know the root.
#[derive(Clone)]
pub struct Set { pub closed: Kind, pub leaves: Vec<Fr> }
impl Set {
    pub fn new(closed: Kind, leaves: &[Fr]) -> Self { Set { closed, leaves: leaves.to_vec() } }
    /// Piece boundaries are fixed, so the old pieces of a growing list are the same roots for everyone.
    pub fn msgs(&self) -> Vec<Msg> {
        let (mut f, mut base) = (zk::Frontier::new(), None);
        self.leaves.chunks(CHUNK).map(|c| {
            let m = Msg::new("SET zkp://net/set").with("kind", name(self.closed)).with("leaves", frs(c));
            let m = if let Some(b) = base { m.with("base", fr(b)) } else { m };
            c.iter().for_each(|l| f.push(*l));
            base = Some(f.root());
            m
        }).collect()
    }
    pub fn upload(&self, net: &dyn Net, to: &[usize]) {
        let ms = &self.msgs();
        std::thread::scope(|s| for &r in to { s.spawn(move || Self::send(ms, net, r)); });
    }
    /// Tries the last piece first; if the relay lacks its base, goes back and then fills forward.
    fn send(ms: &[Msg], net: &dyn Net, r: usize) {
        let Some(mut i) = ms.len().checked_sub(1) else { return };
        for _ in 0..2 * ms.len() { // a malicious relay cannot stall forever
            match ask(net, r, &ms[i]) {
                Some(a) if a.head == "200 OK" => { i += 1; if i == ms.len() { return; } }
                Some(a) if a.head == "412 UNKNOWN_BASE" && i > 0 => i -= 1,
                _ => return,
            }
        }
    }
}
/// Signatures are sorted by relay number: arrival order would leak which relay is near, i.e. the location.
pub fn cert(v: &[(usize, String)]) -> String {
    let mut v: Vec<_> = v.iter().collect();
    v.sort_by_key(|x| x.0);
    v.iter().map(|(i, s)| format!("{i}={s}")).collect::<Vec<_>>().join(",")
}

type Lists = HashMap<(usize, Kind, usize), Vec<Fr>>;
fn bad(s: &str) -> Fail { Fail(vec![Msg::new(s)]) }
fn name(closed: Kind) -> &'static str { ["RESERVED", "CLOSED", "ROOTS"][closed as usize] }
fn page(net: &dyn Net, j: usize, closed: Kind, form: &str, from: usize) -> Result<Msg, Fail> {
    net.call(j, &Msg::new("FEED zkp://net/set").with("kind", name(closed)).with("form", form).with("from", from.to_string())).ok_or_else(|| bad("504 NO_ANSWER"))
}
/// The last (epoch, length) a publisher states.
type Mark = (usize, usize);
/// Place of a publisher's latest list, or the header of its list at a requested place: (place, root, signature). Anything beyond the request is refused.
fn mark(net: &dyn Net, p: &Params, j: usize, closed: Kind, at: Option<Mark>) -> Result<(Mark, Fr, String, usize), Fail> {
    let ask = Msg::new("PUBLISH zkp://net/set").with("kind", name(closed));
    let h = net.call(j, &match at { Some((g, n)) => ask.with("gen", g.to_string()).with("count", n.to_string()), None => ask }).ok_or_else(|| bad("504 NO_ANSWER"))?;
    let (Ok(n), Ok(root), Ok(sig)) = (num::<usize>(&h, "count"), h.fr("root"), h.get("sig")) else { return Err(Fail(vec![h])) };
    let g = num::<usize>(&h, "gen").ok().filter(|g| *g < 1 << 40).ok_or_else(|| bad("403 BAD_HEAD"))?;
    let fits = match at {
        Some((TICK, _)) => g > TICK && n > 0, // latest beat
        Some((a, _)) if a > TICK => g == a && n > 0,
        _ => g < TICK && listed_at(closed, n) && at.map_or(true, |a| (g, n) <= a),
    };
    if !fits || n > p.cap { return Err(bad("403 BAD_HEAD")); }
    // Which window a beat falls in is not voted on: if wrong, the leaves do not match the root.
    let win = if g > TICK { num::<usize>(&h, "win").ok().filter(|w| *w < TICK).ok_or_else(|| bad("403 BAD_HEAD"))? } else { g };
    Ok(((g, n), root, sig.to_string(), win))
}
/// the place reached by n-f publishers; if `at` = (TICK, 0), the beat they reached.
fn marks(net: &dyn Net, p: &Params, closed: Kind, at: Option<Mark>, why: &mut Vec<Msg>) -> Option<Mark> {
    let got: Vec<_> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..p.n).map(|j| s.spawn(move || mark(net, p, j, closed, at))).collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut v = vec![];
    for x in got { match x { Ok(x) => v.push(x.0), Err(e) => why.extend(e.0) } }
    v.sort_by(|a, b| b.cmp(a));
    v.get(p.strong() - 1).copied()
}
/// Publisher j's list at the requested (or latest) place: (epoch, leaves). `old`: those fetched before. The root is approved by n-f relays: the leaves are genuine, and
/// the publisher cannot give anyone a different list of this length.
fn fetch(net: &dyn Net, p: &Params, j: usize, closed: Kind, at: Option<Mark>, old: &Lists) -> Result<(usize, Vec<Fr>, usize), Fail> {
    let ((g, n), root, sig, win) = mark(net, p, j, closed, at)?;
    let half = p.cap / 2;
    // If this epoch was never fetched, start from the second half of the previous window.
    let mut l = old.get(&(j, closed, win)).cloned()
        .or_else(|| old.get(&(j, closed, win.checked_sub(1)?)).filter(|l| l.len() == p.cap).map(|l| l[half..].to_vec())).unwrap_or_default();
    l.truncate(n); // the list only grows at the end: a shorter one is a prefix of a longer one (the root is checked below)
    while l.len() < n {
        let r = page(net, j, closed, "LEAVES", win * half + l.len())?.frs("items").map_err(|_| bad("403 BAD_FEED"))?;
        if r.is_empty() { return Err(bad("403 BAD_FEED")); }
        let room = n - l.len();
        l.extend(r.into_iter().take(room));
    }
    if zk::tree(&l, None).0 != root { return Err(bad("403 BAD_FEED")); }
    let (s, stmt, all) = (Set::new(closed, &l), head_stmt(j, closed, g, n, &fr(root)), (0..p.n).collect::<Vec<_>>());
    let m = Msg::new("HEAD zkp://net/set").with("pub", j.to_string()).with("kind", name(closed)).with("gen", g.to_string()).with("count", n.to_string()).with("root", fr(root)).with("pubsig", sig);
    let (mut ok, mut no) = collect_set(net, p, &all, &m, &stmt, std::slice::from_ref(&s), &mut |_| ());
    if ok.len() < p.strong() && no.iter().all(|r| !r.head.starts_with("409")) { // for relays that fell behind, the certificates of everyone in the list
        for c in fetch_certs(net, p, j, closed, win * half, &l, 0)? { collect(net, p, &all, &c, ""); }
        (ok, no) = collect_set(net, p, &all, &m, &stmt, std::slice::from_ref(&s), &mut |_| ());
    }
    if ok.len() < p.strong() { return Err(Fail(no)); }
    if closed != ROOTS { // an approved root enters the list of roots
        let c = Msg::new("CERT zkp://net/set").with("kind", "HEAD").with("list", name(closed)).with("pub", j.to_string()).with("gen", g.to_string())
            .with("count", n.to_string()).with("root", fr(root)).with("cert", cert(&ok));
        collect(net, p, &all, &c, "");
    }
    Ok((g, l, win))
}
/// Verified certificates of the leaves l[from..]; l starts at `base` in the publisher's sequence.
fn fetch_certs(net: &dyn Net, p: &Params, j: usize, closed: Kind, base: usize, l: &[Fr], from: usize) -> Result<Vec<Msg>, Fail> {
    let mut out = vec![];
    while from + out.len() < l.len() {
        let (r, at) = (page(net, j, closed, "CERTS", base + from + out.len())?, out.len());
        for x in r.get("items").unwrap_or("").split(',').take(l.len() - from - at) {
            let m = unhex(x).and_then(|b| String::from_utf8(b).ok()).and_then(|t| Msg::parse(&t)).ok_or_else(|| bad("403 BAD_FEED"))?;
            match p.cert_leaf(&m) { Ok((c, k)) if k.contains(&(closed, l[from + out.len()])) => out.push(c), _ => return Err(bad("403 BAD_FEED")) }
        }
    }
    Ok(out)
}

#[derive(Clone, Default)]
pub struct Slot { pub used: bool,
    /// burning has started; an unfinished burn is repeated with the same values
    pub burning: bool,
    /// the event the slot was given to; an unfinished spend can only be repeated with the same event
    pub event: Option<String>,
    /// proof prepared in advance
    pub ready: Option<Ready>,
    /// Some(burned?): there is a closing certificate
    pub closed: Option<bool> }
#[derive(Clone)]
pub struct Ready { nf: Fr, vc: Fr, hidden: Option<(Kind, Fr, Fr)>, /// fields independent of the event: proof, commitment, root refresh
    base: Msg, now: u64, key: SigningKey, pub sets: Vec<Set> }
#[derive(Clone)]
pub struct Resv { pub rid: Fr, pub r: Fr, pub zone: u64, /// units per slot
    pub w: u64, /// (unit and shape: `zk::weight`)
    pub slots: Vec<Slot>,
    /// if a batch burn certificate was received, which values were real
    pub batch: Option<[bool; zk::SLOTS]>,
    /// closed; a second attempt would be refused and leave the account in a half-finished step
    pub done: bool }
#[derive(Clone)]
pub struct Client { pub sk: Fr, pub b: u64, pub r: Fr, pub seq: u64, pub resv: Vec<Resv>,
    /// Recorded before sending; if interrupted, `resume` repeats the same message.
    pub pending: Option<Step>,
    /// Certificates of our own account steps; already tied to the account.
    pub certs: Vec<Msg>,
    /// EVERYONE'S closing certificates. Sending only our own along with an account step would tie the spends to the account.
    pub pool: HashMap<String, Msg>,
    /// Lists obtained from publishers: (publisher, closing?, epoch)
    lists: HashMap<(usize, Kind, usize), Vec<Fr>>,
    /// Window in which the beat lists start
    wins: HashMap<(usize, Kind, usize), usize>,
    /// Shared list of roots (`refresh`). If None a step only shows its own roots, so their age is visible; if Some, it never falls back to that.
    pub anchors: Option<Vec<Fr>>,
    /// The network's epoch (`sync`). Public in every message; everyone should use the same.
    pub epoch: u64,
    /// The account does not exist on the network yet; the first `claim` opens it.
    pub fresh: bool,
    /// Value per slot for reservations opened from now on (1..=2^40). Relays cannot see it.
    pub unit: u64,
    /// Should the slots of reservations opened from now on be worth 1, 2, 4, ..., 128 units? Relays cannot see it. The unit must be at most 2^33.
    pub geo: bool,
    /// Issued payment requests: x -> rho. If lost, the payment cannot be collected.
    pub invoices: HashMap<String, Fr>,
    /// Accepted, uncollected payments: the payment and its leaf
    pub inbox: Vec<(zk::Note, Fr)>,
    /// Openings of zone-bound requests: rho -> (base, zone)
    pub zoned: HashMap<String, (Fr, u64)>,
    /// Payments prepared for or being spent directly, by leaf
    pub passes: HashMap<String, Pass>,
    /// All accepted payments; the same certificate is not counted twice
    pub accepted: HashSet<String>,
    /// Anonymous tokens to go first at a full relay; earned by `ROLL`. `PASS` does not use them: that would reveal who has an account.
    pub tokens: Vec<Token>,
    /// After a received payment is listed, it waits at most this long before being spent with `pass` (the time is drawn per note between 0 and this).
    /// One day by default. Zero: no waiting; then, in a small zone, the moment of spending reveals which payment the money came from.
    pub linger: std::time::Duration,
    /// Leaf of an uncollected payment -> when it was first seen in the list
    seen: HashMap<String, std::time::SystemTime>,
    /// Started payments: request -> (amount, source). Repeating the same request continues from the same source (`cash`).
    pub bills: HashMap<String, (u64, String)>,
    /// Called **before** an irreversible request is sent; if it returns `false`, nothing is sent. For the application that writes the wallet to disk.
    pub journal: Option<std::sync::Arc<dyn Fn(&Client) -> bool + Send + Sync>>,
    /// Leaf -> the relays' joint signature (`seal_up`). If lost it is requested again, but the moment of asking may be linked to the spend.
    pub seals: HashMap<String, Seal>,
    /// Leaves that were born but not signed yet: real ones and padding (empty `ROLL`, burn padding, zero change) are not told apart. What is requested again
    /// depends only on this, i.e. on the leaves the relays saw and their own answers (Theorem 2').
    pub owed: HashMap<String, Kind>,
    /// Ring of a network without a list; set by `seal_up`. While set, `SPEND` and `PASS` do not look at the list.
    ring: Option<std::sync::Arc<Seals>> }
mod store;
/// If `event` is set the note is on its way: it can only be repeated with the same payment, not collected.
#[derive(Clone)]
pub struct Pass { note: zk::Note, ready: Option<Ready>, pub event: Option<String>, /** got q approvals */ pub done: bool }
#[derive(Clone)]
pub struct Step { pub m: Msg, /// the hidden roots: kind, root, commitment secret
    pub hidden: Vec<(Kind, Fr, Fr)>, sets: Vec<Set>, new: Fr, r: Option<Fr>, sigma: String, b1: u64, r1: Fr, resv: Option<Resv>, old: Option<usize>, took: Vec<Fr>,
    /// witness of the ROLL: if the epoch changes the same step is proven again
    roll: Option<Box<zk::Roll>> }
impl Resv { pub fn s(&self) -> usize { self.zone.count_ones() as usize } }
pub fn mask(ids: &[usize]) -> u64 { ids.iter().fold(0, |m, i| m | 1 << i) }
/// The zone from the shared menu that gives q approvals fastest. The menu must be the same for everyone: M zones shrink the anonymity set at most M times (Theorem 3).
pub fn pick_zone(menu: &[u64], rtt: &[f64], q: usize) -> Option<u64> {
    let t = |z: u64| { let mut v: Vec<_> = (0..rtt.len()).filter(|i| z >> i & 1 == 1).map(|i| rtt[i]).collect(); v.sort_by(f64::total_cmp); v.get(q - 1).copied() };
    menu.iter().filter_map(|&z| Some((t(z)?, z))).min_by(|a, b| a.0.total_cmp(&b.0)).map(|x| x.1)
}
#[derive(Debug)]
pub struct Fail(pub Vec<Msg>);

impl Client {
    pub fn new(b: u64) -> Self { Client { sk: Fr::rand(&mut OsRng), b, r: Fr::rand(&mut OsRng), seq: 0, resv: vec![], pending: None, certs: vec![], pool: HashMap::new(), lists: HashMap::new(), wins: HashMap::new(), zoned: HashMap::new(), passes: HashMap::new(), anchors: None, epoch: 0, fresh: false, unit: 1, geo: false, invoices: HashMap::new(), inbox: vec![], accepted: HashSet::new(), tokens: vec![], linger: std::time::Duration::from_secs(86_400), seen: HashMap::new(), bills: HashMap::new(), journal: None, seals: HashMap::new(), owed: HashMap::new(), ring: None } }
    /// A user without an account on the network.
    pub fn join() -> Self { Client { fresh: true, ..Client::new(0) } }
    pub fn acct(&self) -> String { fr(zk::acct(self.sk)) }
    pub fn commitment(&self) -> String { fr(zk::state(self.sk, self.b, self.r)) }
    fn note_down(&self) -> Result<(), Fail> { if self.journal.as_ref().map_or(true, |j| j(self)) { Ok(()) } else { Err(bad("500 NOT_SAVED")) } }
    /// A client back from disk: finishes the incomplete account step, hiding its roots in the shared list. Returns whether there was one.
    pub fn finish(&mut self, net: &dyn Net, p: &Params) -> Result<bool, Fail> {
        let Some(st) = &self.pending else { return Ok(false) };
        let sets = st.sets.clone();
        if sets.iter().any(|s| !s.leaves.is_empty()) { self.refresh(net, p, &sets.iter().collect::<Vec<_>>())?; }
        self.resume(net, p).map(|_| true)
    }

    /// (Re)sends the recorded step. A relay approves the same step a second time too, so repeating is safe.
    pub fn resume(&mut self, net: &dyn Net, p: &Params) -> Result<(), Fail> {
        // The same new, r and sigma: the text the relays vote on does not change, earlier approvals stay valid.
        // If it cannot be proven in the new epoch (the closed reservation expired) the message at hand is tried; relays accept it for GRACE more epochs.
        // If a step without a list lost its signatures (reopened wallet) the message at hand is tried; after `seal_up` it is proven again.
        self.tune(p);
        if let Some(Step { m, roll: Some(c), .. }) = &self.pending {
            let can = |w: u64| zk::born(w) <= self.epoch && self.epoch - zk::born(w) <= zk::LIFE;
            if c.now < self.epoch && can(c.new_w) && (can(c.w) || !c.live) {
                let c = zk::Roll { now: self.epoch, ..(**c).clone() };
                if let Ok(new) = self.roll_text(&c, m.get("rcom").is_ok()) {
                    let st = self.pending.as_mut().unwrap();
                    (st.m, st.roll) = (new, Some(Box::new(c)));
                }
            }
        }
        let Some(st) = self.pending.clone() else { return Ok(()) };
        let desk = self.desk(net, p, true);
        let c = self.wire(&st).submit(&desk, p, &self.certs, &self.pool, self.anchors.as_deref());
        self.keep_tokens(desk.done());
        let (c, r) = (c?, st.r);
        self.apply(st, c);
        // A signature is requested for a padding leaf too: otherwise it would show that no reservation was opened. If unavailable, `seal_up` completes it.
        if let Some(r) = r { self.seal_now(net, p, &[(RESERVED, r)]); }
        Ok(())
    }
    fn wire(&self, st: &Step) -> Wire { Wire { m: st.m.clone(), hidden: st.hidden.clone(), sets: st.sets.clone(), new: st.new, r: st.r, sigma: st.sigma.clone(), acct: self.acct(), seq: self.seq + 1 } }
    fn apply(&mut self, st: Step, c: Msg) {
        if let Some(r) = st.r { self.pool.insert(fr(r), c.clone()); }
        self.certs.push(c);
        (self.b, self.r, self.seq, self.pending) = (st.b1, st.r1, self.seq + 1, None);
        self.fresh = false;
        self.inbox.retain(|x| !st.took.contains(&x.1));
        if let Some(i) = st.old { self.resv[i].done = true; }
        self.resv.extend(st.resv);
    }
    /// A chain of empty CLAIM + ROLL for `beats` beats spent offline. The `Parcel::wire`s are given to a custodian: it sees the account and the messages,
    /// but can neither see nor change the key and balance. No other account step may be taken before the chain ends or the custodian is stopped:
    /// two different steps with the same sequence number lock the account.
    pub fn stock(&self, p: &Params, beats: usize, zone: u64, leaves: &[Fr], closed: &[Fr]) -> Result<Vec<Parcel>, Fail> {
        struct Nowhere;
        impl Net for Nowhere { fn call(&self, _: usize, _: &Msg) -> Option<Msg> { None } }
        if self.pending.is_some() || self.fresh { return Err(Fail(vec![Msg::new("409 NOT_READY")])); }
        let (mut c, mut out) = (self.clone(), vec![]);
        c.inbox.clear();
        for i in 0..2 * beats {
            let _ = if i % 2 == 0 { c.claim_or_idle(&Nowhere, p, closed).map(|_| ()) } else { c.roll_like(&Nowhere, p, None, 0, zone, leaves, closed).map(|_| ()) };
            let st = c.pending.take().expect("could not prepare the step");
            out.push(Parcel { wire: c.wire(&st), step: st.clone() });
            c.apply(st, Msg::new(""));
        }
        Ok(out)
    }
    /// Applies the steps sent by the custodian to our own state using the certificates it brought. Returns the number of steps applied.
    pub fn absorb(&mut self, p: &Params, stock: &[Parcel], certs: &[Msg]) -> Result<usize, Fail> {
        for (x, c) in stock.iter().zip(certs) {
            let (c, _) = p.cert_leaf(c).map_err(|e| Fail(vec![Msg::new(&e)]))?;
            let same = x.wire.seq == self.seq + 1 && c.get("acct") == Ok(&x.wire.acct) && c.get("seq") == Ok(&x.wire.seq.to_string())
                && c.get("new") == Ok(&fr(x.wire.new)) && c.get("sigma") == Ok(&x.wire.sigma);
            if !same { return Err(Fail(vec![Msg::new("409 WRONG_PARCEL")])); }
            self.apply(x.step.clone(), c);
        }
        Ok(stock.len().min(certs.len()))
    }
    fn step(&mut self, net: &dyn Net, p: &Params, st: Step) -> Result<(), Fail> {
        if self.pending.is_some() { return Err(Fail(vec![Msg::new("409 PENDING_STEP")])); }
        self.pending = Some(st);
        if let Err(e) = self.note_down() { self.pending = None; return Err(e); }
        self.resume(net, p)
    }
    /// Gets the shared list (Theorem 4). Compares the approved lists of all publishers; picks the first suitable one in random order:
    /// it must contain `mine` and three quarters of the last cap/2 leaves in the lists of at least f+1 other publishers. One of those is honest, so a narrow
    /// list cannot pass. If `mine` is not in the last window, earlier epochs are tried.
    pub fn shared_set(&mut self, net: &dyn Net, p: &Params, closed: Kind, mine: &[Fr]) -> Result<Set, Fail> {
        let mut why = vec![];
        // First everyone is asked how far they got. The place reached by n-f publishers lies between the slowest and the fastest honest one.
        // When everyone looks at the list in the same place, a publisher cannot tell users apart, since there is one vote per (publisher, epoch, length).
        match marks(net, p, closed, None, &mut why) {
            Some((top, len)) => for g in (0..=top).rev() {
                if let Some(s) = self.pick(net, p, closed, mine, (g, if g == top { len } else { p.cap }), &mut why) { return Ok(s); }
            },
            None => if why.iter().all(|m| m.head != "404 EMPTY_LIST") { return Err(Fail(why)) },
        }
        // If the leaf is not in the grid lists yet, the lists of the latest beat. The rule is the same: a common beat, one root per publisher.
        if let Some((t, _)) = marks(net, p, closed, Some((TICK, 0)), &mut why) {
            self.lists.retain(|k, _| k.1 != closed || k.2 < TICK);
            if let Some(s) = self.pick(net, p, closed, mine, (t, 0), &mut why) { return Ok(s); }
        }
        why.push(Msg::new("404 NOT_LISTED"));
        Err(Fail(why))
    }
    /// A random one of the suitable lists exactly at `at`.
    fn pick(&mut self, net: &dyn Net, p: &Params, closed: Kind, mine: &[Fr], at: Mark, why: &mut Vec<Msg>) -> Option<Set> {
        let mut now = self.windows(net, p, closed, at, why);
        rand::seq::SliceRandom::shuffle(&mut now[..], &mut OsRng);
        let sets: Vec<HashSet<Fr>> = now.iter().map(|x| self.lists[&(x.0, closed, x.1)].iter().copied().collect()).collect();
        for (k, &(j, gj)) in now.iter().enumerate() {
            // The list of a publisher that fell behind is used only for comparison.
            if gj != at.0 || at.0 < TICK && self.lists[&(j, closed, gj)].len() != at.1 { continue; }
            if !mine.iter().all(|m| sets[k].contains(m)) { continue; }
            let covers = now.iter().filter(|&&(i, gi)| i != j && {
                let b = &self.lists[&(i, closed, gi)];
                let tail = &b[b.len().saturating_sub(p.cap / 2)..];
                4 * tail.iter().filter(|x| sets[k].contains(x)).count() >= 3 * tail.len()
            }).count();
            if covers < (p.f + 1).min(p.n - 1) { why.push(Msg::new("409 THIN_LIST")); continue; }
            match self.take(net, p, j, closed, gj) { Ok(s) => { if closed == CLOSED { self.sight(&s.leaves); } return Some(s) } Err(e) => why.extend(e.0) }
        }
        None
    }
    /// Adds the root refresh to a step. Returns the message and the lists to upload if the relay lacks them; if there is a shared list, only that.
    fn attach(&self, m: &Msg, hidden: &[(Kind, Fr, Fr)], below: &[Set]) -> Result<(Msg, Vec<Set>), Fail> { attach(m, hidden, below, self.anchors.as_deref()) }
    /// Gets the shared list of roots; `sets`: lists to be used in the coming steps. A custodian calls it with its own empty client too.
    pub fn refresh(&mut self, net: &dyn Net, p: &Params, sets: &[&Set]) -> Result<(), Fail> {
        let mine: Vec<_> = sets.iter().map(|s| zk::anchor(s.closed, zk::tree(&s.leaves, None).0)).collect();
        let l = self.shared_set(net, p, ROOTS, &mine)?.leaves;
        // Prepared spends are rebound to the new list; one whose root dropped out is discarded and prepared again.
        for s in self.resv.iter_mut().flat_map(|v| &mut v.slots) {
            s.ready = s.ready.take().and_then(|r| if r.hidden.is_none() { Some(r) } else { Some(Ready { base: stamp(freshen(&r.base, &[r.hidden?], &l).ok()?, WORK), sets: vec![Set::new(ROOTS, &l)], ..r }) });
        }
        for x in self.passes.values_mut().filter(|x| !x.done) {
            x.ready = x.ready.take().and_then(|r| if r.hidden.is_none() { Some(r) } else { Some(Ready { base: stamp(freshen(&r.base, &[r.hidden?], &l).ok()?, WORK), sets: vec![Set::new(ROOTS, &l)], ..r }) });
        }
        self.anchors = Some(l);
        Ok(())
    }
    /// Gets every publisher's list at the requested place, or its last approved one if it has not got there: (publisher, epoch).
    fn windows(&mut self, net: &dyn Net, p: &Params, closed: Kind, at: Mark, why: &mut Vec<Msg>) -> Vec<(usize, usize)> {
        let old = &self.lists;
        let got: Vec<_> = std::thread::scope(|s| {
            let hs: Vec<_> = (0..p.n).map(|j| s.spawn(move || fetch(net, p, j, closed, Some(at), old))).collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let mut out = vec![];
        for (j, r) in got.into_iter().enumerate() {
            match r { Ok((g, l, w)) => { self.lists.insert((j, closed, g), l); self.wins.insert((j, closed, g), w); out.push((j, g)); } Err(e) => why.extend(e.0) }
        }
        out
    }
    /// The latest list of a single publisher without comparison. For testing only; a client should use `shared_set`.
    pub fn set_from(&mut self, net: &dyn Net, p: &Params, j: usize, closed: Kind) -> Result<Set, Fail> {
        let (g, l, w) = fetch(net, p, j, closed, None, &self.lists)?;
        self.lists.insert((j, closed, g), l);
        self.wins.insert((j, closed, g), w);
        self.take(net, p, j, closed, g)
    }
    /// The crowd in a list against an attacker with at most `a` accounts: the leaves outside the `a` accounts with the most leaves.
    /// An upper bound: padding and the owners of small accounts are not visible. A leaf with an unknown certificate is not counted.
    pub fn crowd(&self, leaves: &[Fr], a: usize) -> usize {
        let mut n = HashMap::<&str, usize>::new();
        for l in leaves { if let Some(x) = self.pool.get(&fr(*l)).and_then(|c| c.get("acct").ok()) { *n.entry(x).or_insert(0) += 1; } }
        let mut n: Vec<_> = n.into_values().collect();
        n.sort_by(|x, y| y.cmp(x));
        n.iter().skip(a).sum()
    }
    /// Adds the certificates of the chosen list to the pool.
    fn take(&mut self, net: &dyn Net, p: &Params, j: usize, closed: Kind, g: usize) -> Result<Set, Fail> {
        let l = &self.lists[&(j, closed, g)];
        let from = l.iter().position(|x| !self.pool.contains_key(&fr(*x))).unwrap_or(l.len());
        let new = fetch_certs(net, p, j, closed, self.wins[&(j, closed, g)] * (p.cap / 2), l, from)?;
        for (x, c) in l[from..].iter().zip(new) { self.pool.entry(fr(*x)).or_insert(c); }
        Ok(Set::new(closed, l))
    }
    /// The first opening with an empty list: it is obvious that nothing was closed. If there is a shared list, use `roll(None, ..)`.
    pub fn reserve(&mut self, net: &dyn Net, p: &Params, zone: u64) -> Result<Fr, Fail> { Ok(self.roll(net, p, None, zone, &[], &[])?.1) }
    fn sealed(&self, leaf: Fr) -> Result<Seal, Fail> { self.seals.get(&fr(leaf)).cloned().ok_or_else(|| bad("404 NOT_SEALED")) }
    /// The network decides the path: if `p.seals` is set this client does not look at the list.
    fn tune(&mut self, p: &Params) { if p.seals.is_some() { self.ring = p.seals.clone(); } }
    /// Can the leaf be proven: it needs its signature without a list, or a place in `list` with one.
    fn shown(&self, list: &[Fr], leaf: Fr) -> bool { if self.ring.is_some() { self.seals.contains_key(&fr(leaf)) } else { list.contains(&leaf) } }
    /// Leaves to be used. In the normal flow all of them already went through `owed`; this is for those whose signature was lost later.
    fn wanted(&self) -> Vec<(Kind, Fr)> {
        let half = self.passes.iter().filter(|x| x.1.event.is_some() && !x.1.done).filter_map(|x| unfr(x.0));
        let ends = self.resv.iter().filter(|r| !r.done && !self.expired(r)).flat_map(|r| self.closing(r)).flatten();
        self.resv.iter().filter(|r| !r.done).map(|r| (RESERVED, r.r)).chain(self.inbox.iter().map(|x| x.1).chain(half).chain(ends).map(|l| (CLOSED, l))).collect()
    }
    /// Is any burn padding still waiting for its signature? Stopping when a real one is missing but going on when padding is missing would tell which is which.
    fn padding_owed(&self, r: &Resv) -> bool { (0..zk::SLOTS).any(|i| self.owed.contains_key(&fr(zk::closed(zk::dummy(self.sk, r.r, i), true)))) }
    /// Closing leaves of a reservation: a single one for a batch burn, otherwise per slot (none if not closed).
    fn closing(&self, r: &Resv) -> Vec<Option<Fr>> {
        let nf = |i| zk::nullifier(self.sk, r.r, i);
        match r.batch {
            Some(real) => vec![Some(zk::batch(&(0..zk::SLOTS).map(|i| if real[i] { nf(i) } else { zk::dummy(self.sk, r.r, i) }).collect::<Vec<_>>()))],
            None => r.slots.iter().enumerate().map(|(i, s)| Some(zk::closed(nf(i), s.closed?))).collect(),
        }
    }
    /// Gets signatures for the given leaves at the same time; returns the errors of those that failed. The insertion order is not random, but requests run concurrently.
    fn seal_now(&mut self, net: &dyn Net, p: &Params, want: &[(Kind, Fr)]) -> Vec<Fail> {
        let Some(s) = p.seals.clone() else { return vec![] };
        self.tune(p);
        for (k, l) in want { self.owed.insert(fr(*l), *k); }
        let got: Vec<_> = std::thread::scope(|t| { let h: Vec<_> = want.iter().map(|&(k, l)| { let s = &s; t.spawn(move || joint_seal(net, p, s, k, l)) }).collect(); h.into_iter().map(|h| h.join().unwrap()).collect() });
        let mut bad = vec![];
        for (&(_, l), x) in want.iter().zip(got) {
            match x { Err(e) => bad.push(e), Ok(x) => {
                self.owed.remove(&fr(l));
                self.seals.insert(fr(l), x);
                if self.inbox.iter().any(|n| n.1 == l) || self.resv.iter().any(|v| v.r == l) { self.seen.entry(fr(l)).or_insert_with(std::time::SystemTime::now); } // the wait before spending counts from here
            } }
        }
        if !want.is_empty() { let _ = self.note_down(); } // a signature not written to disk would be requested again; the moment of asking is a trace too
        bad
    }
    /// In a network without a list, gets a joint signature for every leaf lacking one and leaves the others alone. Returns the number of new signatures.
    /// Signatures are requested the moment a leaf is born anyway (`roll`, `close`, `finalize`, `accept`); this call is only for those unavailable then or lost.
    /// Missing ones are requested together, so relays may link them to each other; if requested right before a spend, to the spend as well.
    pub fn seal_up(&mut self, net: &dyn Net, p: &Params) -> Result<usize, Fail> {
        if p.seals.is_none() { return Ok(0); }
        self.tune(p);
        let mut miss: Vec<(Kind, Fr)> = self.wanted().into_iter().filter(|x| !self.seals.contains_key(&fr(x.1)) && !self.owed.contains_key(&fr(x.1))).collect();
        miss.extend(self.owed.iter().filter_map(|(l, k)| Some((*k, unfr(l)?))));
        miss.sort_by_key(|x| fr(x.1)); // the order depends only on public values
        miss.dedup();
        let mut bad = self.seal_now(net, p, &miss);
        // The certificate may never have been spread (a process that died right after accepting): the copies at hand are spread and it is requested once more.
        let left: Vec<_> = miss.iter().copied().filter(|x| !self.seals.contains_key(&fr(x.1))).collect();
        if !left.is_empty() {
            for (_, l) in &left { if let Some(c) = self.pool.get(&fr(*l)) { collect(net, p, &(0..p.n).collect::<Vec<_>>(), c, ""); } }
            bad = self.seal_now(net, p, &left);
        }
        if miss.iter().any(|x| !self.seals.contains_key(&fr(x.1))) { return Err(Fail(bad.into_iter().flat_map(|e| e.0).collect())); }
        Ok(miss.len())
    }
    /// Signatures for `ROLL`, in the circuit's order
    fn roll_seals(&self, c: &zk::Roll) -> Result<Vec<Seal>, Fail> {
        let mut v = vec![attest::blank(); match c.fin { zk::Fin::Batch(..) => 2, _ => 1 + zk::SLOTS }];
        if !c.live { return Ok(v); }
        let r = zk::resv(self.sk, c.rid, c.zone, c.w);
        let nf = |i| zk::nullifier(self.sk, r, i);
        v[0] = self.sealed(r)?;
        match &c.fin {
            zk::Fin::Batch(real, _) => v[1] = self.sealed(zk::batch(&(0..zk::SLOTS).map(|i| if real[i] { nf(i) } else { zk::dummy(self.sk, r, i) }).collect::<Vec<_>>()))?,
            zk::Fin::Slots(x) => for (i, x) in x.iter().enumerate() { if let Some((_, b)) = x { v[1 + i] = self.sealed(zk::closed(nf(i), *b))?; } },
        }
        Ok(v)
    }
    fn roll_text(&self, c: &zk::Roll, listed: bool) -> Result<Msg, Fail> {
        if listed { return Ok(roll_msg(c, self.seq + 1)); }
        let s = self.ring.as_ref().ok_or_else(|| bad("404 NOT_SEALED"))?;
        let x = RollSealed { s: c.clone(), seals: self.roll_seals(c)?, ring: s.ring.clone() };
        let (mode, key) = match c.fin { zk::Fin::Batch(..) => ("BATCH", attest::k_roll_batch_sealed()), _ => ("SLOTS", attest::k_roll_slots_sealed()) };
        let u = x.public();
        Ok(Msg::new("ROLL zkp://net/state").with("acct", fr(u[0])).with("old", fr(u[1])).with("new", fr(u[2])).with("r", fr(u[3])).with("sigma", fr(u[4]))
            .with("mode", mode).with("now", c.now.to_string()).with("seq", (self.seq + 1).to_string()).with("proof", hex(&zk::prove(key, x))))
    }
    /// leaves: the anonymity set (certified reservations).
    /// The heavy part: done in idle time, before the event is known.
    pub fn prepare(&mut self, ri: usize, i: usize, leaves: &[Fr]) -> Result<(), Fail> { self.resv[ri].slots[i].ready = Some(self.make_ready(ri, i, leaves)?); Ok(()) }
    fn make_ready(&self, ri: usize, i: usize, leaves: &[Fr]) -> Result<Ready, Fail> {
        let rv = &self.resv[ri];
        if self.expired(rv) { return Err(bad("410 EXPIRED")); }
        let (root, path) = if self.ring.is_some() { (Fr::from(0u64), zk::Path::empty()) } else { zk::tree(leaves, Some(leaves.iter().position(|l| *l == rv.r).expect("reservation not in the set"))) };
        let mut seed = [0u8; 32];
        rand::RngCore::fill_bytes(&mut OsRng, &mut seed);
        let key = SigningKey::from_bytes(&seed);
        let c = zk::Spend { sk: self.sk, rid: rv.rid, i, tag: tag(&hex(key.verifying_key().as_bytes())), root, path, zone: rv.zone, w: rv.w, now: self.epoch, rs: Fr::rand(&mut OsRng) };
        let u = c.public();
        if let Some(s) = &self.ring {
            let c = SpendSealed { s: c, seal: self.sealed(rv.r)?, ring: s.ring.clone() };
            let m = Msg::new("SPEND zkp://net/slot").with("nf", fr(u[1])).with("vc", fr(u[4])).with("now", self.epoch.to_string()).with("zone", rv.zone.to_string())
                .with("proof", hex(&zk::prove(attest::k_spend_sealed(), c))).with("key", hex(key.verifying_key().as_bytes()));
            return Ok(Ready { nf: u[1], vc: u[4], hidden: None, base: stamp(m, WORK), now: self.epoch, key, sets: vec![] });
        }
        let hidden = (RESERVED, root, c.rs);
        let m = Msg::new("SPEND zkp://net/slot").with("nf", fr(u[1])).with("vc", fr(u[4])).with("now", self.epoch.to_string()).with("zone", rv.zone.to_string()).with("rcom", fr(u[0]))
            .with("proof", hex(&zk::prove(zk::k_spend(), c))).with("key", hex(key.verifying_key().as_bytes()));
        let (base, sets) = self.attach(&m, &[hidden], &[Set::new(RESERVED, leaves)])?;
        let base = stamp(base, WORK); // the event is not part of the stamp: the work can be done before the event too
        Ok(Ready { nf: u[1], vc: u[4], hidden: Some(hidden), base, now: self.epoch, key, sets })
    }
    /// With a prepared proof it only makes one signature.
    pub fn spend_msg(&self, ri: usize, i: usize, event: &str, leaves: &[Fr]) -> Result<(Msg, String, Fr, Vec<Set>), Fail> {
        let r = match &self.resv[ri].slots[i].ready { Some(r) if r.now == self.epoch => r.clone(), _ => self.make_ready(ri, i, leaves)? };
        let x = zk::mix(event_x(event), r.vc);
        let stmt = spend_stmt(&fr(r.nf), &fr(x), self.resv[ri].zone);
        let m = r.base.with("event", event).with("evsig", hex(&r.key.sign(stmt.as_bytes()).to_bytes()));
        Ok((m, stmt, x, r.sets))
    }
    /// Asks the whole zone: asking only near relays would leak the location (Theorem 3). `accepted` is called as soon as the q-th approval arrives.
    pub fn spend(&mut self, net: &dyn Net, p: &Params, ri: usize, i: usize, event: &str, leaves: &[Fr], accepted: &mut dyn FnMut()) -> Result<Pending, Fail> {
        let zone = self.resv[ri].zone;
        let to: Vec<_> = (0..p.n).filter(|i| zone >> i & 1 == 1).collect();
        self.spend_to(net, p, ri, i, event, leaves, &to, accepted)
    }
    /// Chooses the targets by hand; only for testing and simulating attacks.
    pub fn spend_to(&mut self, net: &dyn Net, p: &Params, ri: usize, i: usize, event: &str, leaves: &[Fr], to: &[usize], accepted: &mut dyn FnMut()) -> Result<Pending, Fail> {
        self.tune(p);
        let sl = &self.resv[ri].slots[i];
        if sl.used && sl.event.as_deref() != Some(event) { return Err(Fail(vec![Msg::new("409 SLOT_USED")])); }
        let (m, stmt, x, sets) = self.spend_msg(ri, i, event, leaves)?;
        let sl = &mut self.resv[ri].slots[i];
        let was = (sl.used, sl.event.clone());
        (sl.used, sl.event) = (true, Some(event.into())); // before sending: the same slot is not given to a second event
        if let Err(e) = self.note_down() { let sl = &mut self.resv[ri].slots[i]; (sl.used, sl.event) = was; return Err(e); }
        let desk = self.desk(net, p, false);
        let (ok, bad) = collect_set(&desk, p, to, &m, &stmt, &sets, &mut |k| if k == p.q { accepted() });
        self.keep_tokens(desk.done());
        if ok.len() < p.q { return Err(Fail(bad)); }
        Ok(Pending { ri, i, m, stmt, x, sigs: ok, sets })
    }
    fn desk<'a>(&mut self, net: &'a dyn Net, p: &'a Params, more: bool) -> Desk<'a> {
        self.tokens.retain(|t| t.period + 1 >= self.epoch);
        Desk::new(net, p, self.epoch, self.tokens.pop(), more)
    }
    fn keep_tokens(&mut self, v: Vec<Token>) { self.tokens.extend(v); let n = self.tokens.len(); self.tokens.drain(..n.saturating_sub(8 * crate::token::BATCH)); }
    fn resv_nf(&self, ri: usize, i: usize) -> Fr { zk::nullifier(self.sk, self.resv[ri].r, i) }
    /// Completes to finality inside the zone. For K=1 a weak approval is already final and no more approvals are requested.
    pub fn finalize(&mut self, net: &dyn Net, p: &Params, d: &Pending) -> Result<Fr, Fail> {
        let (zone, need) = (self.resv[d.ri].zone, p.fin(self.resv[d.ri].s()));
        let rest: Vec<_> = (0..p.n).filter(|i| d.sigs.len() < need && zone >> i & 1 == 1 && d.sigs.iter().all(|s| s.0 != *i)).collect();
        let (mut ok, bad) = collect_set(net, p, &rest, &d.m, &d.stmt, &d.sets, &mut |_| ());
        ok.extend(d.sigs.clone());
        if ok.len() < need { return Err(Fail(bad)); }
        let nf = d.m.fr("nf").unwrap();
        self.publish(net, p, nf, d.x, zone, &ok);
        self.resv[d.ri].slots[d.i].closed = Some(false);
        self.seal_now(net, p, &[(CLOSED, zk::closed(nf, false))]);
        Ok(zk::closed(nf, false))
    }
    fn publish(&mut self, net: &dyn Net, p: &Params, nf: Fr, x: Fr, zone: u64, sigs: &[(usize, String)]) {
        let c = Msg::new("CERT zkp://net/slot").with("kind", "FINAL").with("nf", fr(nf)).with("x", fr(x)).with("zone", zone.to_string()).with("cert", cert(sigs));
        let desk = self.desk(net, p, false);
        collect(&desk, p, &(0..p.n).collect::<Vec<_>>(), &c, "");
        self.keep_tokens(desk.done());
        self.pool.insert(fr(zk::closed(nf, x == Fr::from(0u64))), c);
    }
    /// Burns the unused slots in one message; the relay always sees 8 values and cannot tell how many are padding.
    /// Safe for a client back from an old backup too: a spent slot is refused and only its refund is lost.
    /// For K=1 returns one batch leaf, otherwise 8 leaves (padding included); all must be put in the list.
    pub fn close(&mut self, net: &dyn Net, p: &Params, ri: usize, leaves: &[Fr]) -> Vec<Fr> {
        let rv = self.resv[ri].clone();
        if self.expired(&rv) { return vec![]; }
        self.tune(p);
        let real = std::array::from_fn(|i| !rv.slots[i].used || rv.slots[i].burning);
        let seal = match &self.ring { None => None, Some(s) => match self.sealed(rv.r) { Ok(x) => Some((x, s.ring.clone())), Err(_) => return vec![] } };
        let (root, path) = if seal.is_some() { (Fr::from(0u64), zk::Path::empty()) } else { zk::tree(leaves, Some(leaves.iter().position(|l| *l == rv.r).expect("reservation not in the set"))) };
        let c = zk::Burn { sk: self.sk, rid: rv.rid, zone: rv.zone, root, path, real, w: rv.w, now: self.epoch, rs: Fr::rand(&mut OsRng) };
        let (u, hidden) = (c.public(), (RESERVED, root, c.rs));
        let m = Msg::new("BURN zkp://net/slot").with("now", self.epoch.to_string()).with("zone", rv.zone.to_string()).with("z", frs(&u[2..2 + zk::SLOTS]));
        // If the root is not in the shared list, nothing is sent or changed.
        let Ok((m, sets)) = (if seal.is_some() { Ok((m, vec![])) } else { self.attach(&m.with("rcom", fr(u[0])), &[hidden], &[Set::new(RESERVED, leaves)]) }) else { return vec![] };
        for i in 0..zk::SLOTS { (self.resv[ri].slots[i].used, self.resv[ri].slots[i].burning) = (true, real[i]); } // a slot whose burn has started is no longer spent
        if self.note_down().is_err() { self.resv[ri] = rv; return vec![]; }
        let proof = match seal { Some((x, ring)) => zk::prove(attest::k_burn_sealed(), BurnSealed { s: c, seals: vec![x], ring }), None => zk::prove(zk::k_burn(), c) };
        let m = stamp(m.with("proof", hex(&proof)), WORK);
        let to: Vec<_> = (0..p.n).filter(|i| rv.zone >> i & 1 == 1).collect();
        let desk = self.desk(net, p, false);
        let ask = |to: &[usize]| -> Vec<(usize, Msg)> {
            std::thread::scope(|s| {
                let hs: Vec<_> = to.iter().map(|&i| { let (m, desk) = (&m, &desk); s.spawn(move || crate::client::ask(desk, i, m).map(|r| (i, r))) }).collect();
                hs.into_iter().filter_map(|h| h.join().unwrap()).collect()
            })
        };
        let (miss, mut rs): (Vec<_>, Vec<_>) = ask(&to).into_iter().partition(|(_, r)| r.head == "412 UNKNOWN_ROOT");
        if !miss.is_empty() {
            let to: Vec<_> = miss.iter().map(|x| x.0).collect();
            for s in &sets { s.upload(net, &to); }
            rs.extend(ask(&to));
        }
        self.keep_tokens(desk.done());
        if p.k(rv.s()) == 1 { // spent slots have no refund, a single leaf is enough
            let leaf = zk::batch(&u[2..2 + zk::SLOTS]);
            let stmt = batch_stmt(&fr(leaf), rv.zone);
            let ok: Vec<_> = rs.iter().filter_map(|(id, r)| Some((*id, r.get("batch").ok()?.to_string()))).filter(|(id, s)| p.sig_ok(*id, &stmt, s)).collect();
            if ok.len() >= p.fin(rv.s()) {
                let c = Msg::new("CERT zkp://net/slot").with("kind", "BATCH").with("leaf", fr(leaf)).with("zone", rv.zone.to_string()).with("cert", cert(&ok));
                collect(net, p, &(0..p.n).collect::<Vec<_>>(), &c, "");
                self.pool.insert(fr(leaf), c);
                self.resv[ri].batch = Some(real);
                self.seal_now(net, p, &[(CLOSED, leaf)]);
                return vec![leaf];
            }
        }
        let x = Fr::from(0u64);
        let mut out = vec![];
        for i in 0..zk::SLOTS {
            let z = u[2 + i];
            let stmt = spend_stmt(&fr(z), &fr(x), rv.zone);
            let ok: Vec<_> = rs.iter().filter_map(|(id, r)| Some((*id, r.get("sigs").ok()?.split(',').nth(i)?.to_string())))
                .filter(|(id, s)| p.sig_ok(*id, &stmt, s)).collect();
            if ok.len() < p.fin(rv.s()) { continue; }
            self.publish(net, p, z, x, rv.zone, &ok);
            if real[i] { self.resv[ri].slots[i].closed = Some(true); }
            out.push(zk::closed(z, true));
        }
        self.seal_now(net, p, &out.iter().map(|l| (CLOSED, *l)).collect::<Vec<_>>()); // padding included: do not show which are real
        out
    }
    /// A single account step: closes `old` (if any) and opens a new one for `zone` (0: does not open, leaves unspendable padding in the list).
    /// The relay cannot see which was done; an empty step doing nothing is valid too. Returns (refund, leaf entering the list).
    /// leaves and closed: everyone's reservations and closing leaves.
    pub fn roll(&mut self, net: &dyn Net, p: &Params, old: Option<usize>, zone: u64, leaves: &[Fr], closed: &[Fr]) -> Result<(u64, Fr), Fail> {
        // The kind of a fake closing must match the real one: if no zone is opened, the last reservation decides.
        let like = if zone > 0 { zone } else { self.resv.last().map_or(0, |r| r.zone) };
        self.roll_like(net, p, old, zone, like, leaves, closed)
    }
    fn roll_like(&mut self, net: &dyn Net, p: &Params, old: Option<usize>, zone: u64, like: u64, leaves: &[Fr], closed: &[Fr]) -> Result<(u64, Fr), Fail> {
        let fail = |s: &str| Fail(vec![Msg::new(s)]);
        self.tune(p);
        let sealed = self.ring.is_some();
        let (leaves, closed) = if sealed { (&[][..], &[][..]) } else { (leaves, closed) };
        let s = zone.count_ones() as usize;
        let mut c = zk::Roll { sk: self.sk, b: self.b, r0: self.r, r1: Fr::rand(&mut OsRng),
            new_rid: Fr::rand(&mut OsRng), new_zone: zone, new_w: self.packed(), new_k: p.k(s), d: (p.q - p.f) as u64, f: p.f as u64,
            live: false, rid: Fr::rand(&mut OsRng), zone: 0, w: zk::born_at(1, self.epoch), k: 1, now: self.epoch,
            rroot: zk::tree(leaves, None).0, rpath: zk::Path::empty(), root: zk::tree(closed, None).0, rs: Fr::rand(&mut OsRng), cs: Fr::rand(&mut OsRng),
            fin: if p.k(like.count_ones() as usize) == 1 { zk::Fin::Batch([false; zk::SLOTS], zk::Path::empty()) } else { zk::Fin::Slots(vec![None; zk::SLOTS]) } };
        if let Some(ri) = old {
            let rv = &self.resv[ri];
            if rv.done { return Err(fail("409 ALREADY_SETTLED")); }
            if self.expired(rv) { return Err(fail("410 EXPIRED")); }
            if sealed && self.padding_owed(rv) { return Err(fail("404 NOT_SEALED")); }
            let way = |list: &[Fr], l: Fr| if sealed { Some(zk::Path::empty()) } else { list.iter().position(|x| *x == l).map(|q| zk::tree(list, Some(q)).1) };
            (c.live, c.rid, c.zone, c.w, c.k, c.rpath) = (true, rv.rid, rv.zone, rv.w, p.k(rv.s()), way(leaves, rv.r).ok_or_else(|| fail("412 LEAF_NOT_IN_SET"))?);
            c.fin = if let Some(real) = rv.batch {
                let z: Vec<_> = (0..zk::SLOTS).map(|i| if real[i] { zk::nullifier(self.sk, rv.r, i) } else { zk::dummy(self.sk, rv.r, i) }).collect();
                let leaf = zk::batch(&z);
                zk::Fin::Batch(real, way(closed, leaf).ok_or_else(|| fail("412 LEAF_NOT_IN_SET"))?)
            } else {
                zk::Fin::Slots(rv.slots.iter().enumerate().map(|(i, s)| {
                    let l = zk::closed(zk::nullifier(self.sk, rv.r, i), s.closed?);
                    Some((way(closed, l)?, s.closed?))
                }).collect())
            };
        }
        let credit = c.credit();
        if self.b + credit < c.lock() { return Err(fail("402 LOW_BALANCE")); }
        let resv = (s > 0).then(|| Resv { rid: c.new_rid, r: c.leaf(), zone, w: self.packed(), slots: vec![Slot::default(); zk::SLOTS], batch: None, done: false });
        let (m, leaf) = (self.roll_text(&c, !sealed)?, c.leaf());
        let b1 = self.b + credit - c.lock();
        self.step(net, p, Step { hidden: if sealed { vec![] } else { vec![(CLOSED, c.root, c.cs), (RESERVED, c.rroot, c.rs)] }, new: m.fr("new").unwrap(), sigma: m.get("sigma").unwrap().into(), m, sets: if sealed { vec![] } else { vec![Set::new(RESERVED, leaves), Set::new(CLOSED, closed)] }, r: Some(leaf), b1, r1: c.r1, resv, old, took: vec![], roll: Some(Box::new(c.clone())) })?;
        Ok((credit, leaf))
    }
    /// Receiver: a new payment request. The payer passes it to `pay`; each payment needs a new one.
    pub fn invoice(&mut self) -> String {
        let rho = Fr::rand(&mut OsRng);
        let x = fr(zk::invoice(self.sk, rho));
        self.invoices.insert(x.clone(), rho);
        x
    }
    /// Zone-bound request (`K(zone) = 1`): the incoming payment can be collected or spent at once with `pass`. The payer does not learn the zone.
    pub fn invoice_in(&mut self, p: &Params, zone: u64) -> Result<String, Fail> {
        if zone & !p.all() != 0 || (zone.count_ones() as usize) < p.q || p.k(zone.count_ones() as usize) != 1 { return Err(bad("400 BAD zone")); }
        let rho = self.zone_rho(Fr::rand(&mut OsRng), zone);
        let x = fr(zk::invoice(self.sk, rho));
        self.invoices.insert(x.clone(), rho);
        Ok(x)
    }
    fn zone_rho(&mut self, base: Fr, zone: u64) -> Fr {
        let rho = zk::zoned(base, zone);
        self.zoned.insert(fr(rho), (base, zone));
        rho
    }
    fn sight(&mut self, closed: &[Fr]) {
        let now = std::time::SystemTime::now();
        let mine: HashSet<String> = self.inbox.iter().map(|x| fr(x.1)).collect();
        self.seen.retain(|l, _| mine.contains(l) || self.resv.iter().any(|v| !v.done && fr(v.r) == *l));
        if mine.iter().all(|l| self.seen.contains_key(l)) { return; }
        for l in closed { let l = fr(*l); if mine.contains(&l) { self.seen.entry(l).or_insert(now); } }
    }
    /// Time left until this note can be spent with `pass`. For a note not seen in the list yet the whole wait remains. If the clock is set back the wait grows.
    pub fn waits(&self, leaf: Fr) -> std::time::Duration {
        let past = self.seen.get(&fr(leaf)).and_then(|t| t.elapsed().ok()).unwrap_or_default();
        self.pause(leaf, self.linger).saturating_sub(past)
    }
    /// Rest of new collateral (network without a list): random, at most `REST`. The account step is visible; a spend right after it could be linked to the account by timing.
    pub fn rests(&self, ri: usize) -> std::time::Duration {
        let r = self.resv[ri].r;
        let past = self.seen.get(&fr(r)).and_then(|t| t.elapsed().ok()).unwrap_or_default();
        self.pause(r, REST).saturating_sub(past)
    }
    /// Let only this note be spent without waiting. The price: relays may guess from the moment of spending which payment the money came from; if the payer and the receiver
    /// side with the relays, that is enough to recognise the customer (`tools/revisit.py`, `tools/amounts.py`). The change still waits.
    pub fn hurry(&mut self, leaf: Fr) { self.seen.insert(fr(leaf), std::time::UNIX_EPOCH); }
    /// How long this note waits after being listed before it is spent: uniform between 0 and `most`. `pass` applies it through `linger`. Always the same for one note: redrawing on every try would amount to picking the shortest. What it is good for: `tools/revisit.py`, `tools/crowd.py`.
    pub fn pause(&self, leaf: Fr, most: std::time::Duration) -> std::time::Duration {
        let b = unhex(&fr(zk::h(24, &[self.sk, leaf]))).unwrap();
        most.mul_f64(u64::from_le_bytes(b[..8].try_into().unwrap()) as f64 / u64::MAX as f64)
    }
    /// Prepares the spending proof of a listed payment in advance; whom and how much to pay is not known yet.
    pub fn prepare_pass(&mut self, leaf: Fr, closed: &[Fr]) -> Result<(), Fail> {
        self.sight(closed);
        let old = self.passes.get(&fr(leaf)).cloned();
        let note = old.as_ref().map(|x| &x.note).or(self.inbox.iter().find(|x| x.1 == leaf).map(|x| &x.0)).cloned().ok_or_else(|| bad("404 NO_SUCH_PAYMENT"))?;
        let (base, zone) = *self.zoned.get(&fr(note.rho)).ok_or_else(|| bad("400 NOT_ZONED"))?;
        let (root, path) = if self.ring.is_some() { (Fr::from(0u64), zk::Path::empty()) } else { zk::tree(closed, Some(closed.iter().position(|l| *l == leaf).ok_or_else(|| bad("404 NOT_LISTED"))?)) };
        let mut seed = [0u8; 32];
        rand::RngCore::fill_bytes(&mut OsRng, &mut seed);
        let key = SigningKey::from_bytes(&seed);
        let k = hex(key.verifying_key().as_bytes());
        let c = zk::Pass { sk: self.sk, note: note.clone(), base, zone, tag: tag(&k), root, path, cs: Fr::rand(&mut OsRng) };
        let u = c.public();
        let m = Msg::new("PASS zkp://net/slot").with("nf", fr(u[1])).with("vc", fr(u[4])).with("zone", zone.to_string());
        let (hidden, base, sets) = if let Some(s) = &self.ring {
            let c = PassSealed { s: c, seal: self.sealed(leaf)?, ring: s.ring.clone() };
            (None, m.with("proof", hex(&zk::prove(attest::k_pass_sealed(), c))).with("key", k), vec![])
        } else {
            let hidden = (CLOSED, root, c.cs);
            let m = m.with("com", fr(u[0])).with("proof", hex(&zk::prove(zk::k_pass(), c))).with("key", k);
            let (base, sets) = self.attach(&m, &[hidden], &[Set::new(CLOSED, closed)])?;
            (Some(hidden), base, sets)
        };
        let ready = Ready { nf: u[1], vc: u[4], hidden, base: stamp(base, WORK), now: self.epoch, key, sets };
        self.passes.insert(fr(leaf), Pass { note, ready: Some(ready), done: old.as_ref().map_or(false, |x| x.done), event: old.and_then(|x| x.event) });
        Ok(())
    }
    /// The lists a prepared proof relies on; for a client using the shared list the relays already know them.
    pub fn ready_sets(&self, leaf: Fr) -> Vec<Set> { self.passes.get(&fr(leaf)).and_then(|x| x.ready.as_ref()).map_or(vec![], |r| r.sets.clone()) }
    /// Pays `bill` from a received payment without adding it to the account; the change is a new note bound to the same zone. Returns the certificate for the receiver.
    /// If the note has not waited long enough, sends nothing and returns `425 PAUSE seconds` (`linger`, `hurry`).
    /// If interrupted, repeat with the same `bill` and `amount`: relays that voted refuse both another payment and collection.
    pub fn pass(&mut self, net: &dyn Net, p: &Params, leaf: Fr, bill: &str, amount: u64, closed: &[Fr], accepted: &mut dyn FnMut()) -> Result<Msg, Fail> {
        let zone = match self.passes.get(&fr(leaf)) { Some(x) => x.note.rho, None => self.inbox.iter().find(|x| x.1 == leaf).ok_or_else(|| bad("404 NO_SUCH_PAYMENT"))?.0.rho };
        let zone = self.zoned.get(&fr(zone)).ok_or_else(|| bad("400 NOT_ZONED"))?.1;
        let to: Vec<_> = (0..p.n).filter(|i| zone >> i & 1 == 1).collect();
        self.pass_to(net, p, leaf, bill, amount, closed, &to, accepted)
    }
    /// Chooses the targets by hand; only for testing and simulating attacks.
    pub fn pass_to(&mut self, net: &dyn Net, p: &Params, leaf: Fr, bill: &str, amount: u64, closed: &[Fr], to: &[usize], accepted: &mut dyn FnMut()) -> Result<Msg, Fail> {
        // An unfinished CLAIM showed this note's omega together with the account: spending would link the two, and that step could never be approved again.
        if self.pending.as_ref().map_or(false, |s| s.took.contains(&leaf)) { return Err(bad("409 IN_PENDING_STEP")); }
        self.tune(p);
        self.sight(closed);
        if self.passes.get(&fr(leaf)).map_or(true, |x| x.ready.is_none()) { self.prepare_pass(leaf, closed)?; }
        // A payment already on its way does not wait: the moment has been seen.
        let left = self.waits(leaf);
        if self.passes[&fr(leaf)].event.is_none() && self.inbox.iter().any(|x| x.1 == leaf) && !left.is_zero() { return Err(bad(&format!("425 PAUSE {}", left.as_secs() + 1))); }
        let ps = self.passes[&fr(leaf)].clone();
        let (r, zone) = (ps.ready.unwrap(), self.zoned[&fr(ps.note.rho)].1);
        self.pay_with(net, p, r.nf, ps.note.a, zone, bill, amount, |me, event| {
            if ps.event.as_deref().map_or(false, |e| e != event) { return Err(bad("409 SLOT_USED")); }
            // Before sending: the note can no longer be collected, otherwise the account step would be refused and left unfinished.
            if ps.event.is_none() && !me.inbox.iter().any(|x| x.1 == leaf) { return Err(bad("404 NO_SUCH_PAYMENT")); }
            let was = me.inbox.clone();
            me.inbox.retain(|x| x.1 != leaf);
            me.passes.get_mut(&fr(leaf)).unwrap().event = Some(event.into());
            if let Err(e) = me.note_down() { (me.inbox, me.passes.get_mut(&fr(leaf)).unwrap().event) = (was, ps.event.clone()); return Err(e); }
            let stmt = spend_stmt(&fr(r.nf), &fr(zk::mix(event_x(event), r.vc)), zone);
            let m = r.base.clone().with("event", event).with("evsig", hex(&r.key.sign(stmt.as_bytes()).to_bytes()));
            let (ok, bad) = collect_set(net, p, to, &m, &stmt, &r.sets, &mut |k| if k == p.q { accepted() });
            if ok.len() < p.q { me.passes.get_mut(&fr(leaf)).unwrap().ready = None; return Err(Fail(bad)); } // a retry refreshes the root
            me.passes.get_mut(&fr(leaf)).unwrap().done = true;
            Ok(ok)
        })
    }
    fn packed(&self) -> u64 { zk::born_at(if self.geo { self.unit | zk::GEO } else { self.unit }, self.epoch) }
    /// Expired: can be neither spent nor closed, the collateral inside is lost.
    fn expired(&self, v: &Resv) -> bool { zk::born(v.w) + zk::LIFE < self.epoch }
    /// Open reservations with at most `within` epochs left; these should be renewed.
    pub fn due(&self, within: u64) -> Vec<usize> { (0..self.resv.len()).filter(|&i| { let v = &self.resv[i]; !v.done && zk::born(v.w) + zk::LIFE <= self.epoch + within }).collect() }
    /// Learns the network's epoch: the median of at least 2f+1 answers lies between the epochs of two honest relays, so malicious relays cannot shift it alone.
    pub fn sync(&mut self, net: &dyn Net, p: &Params) -> Result<u64, Fail> {
        let mut v: Vec<u64> = std::thread::scope(|s| {
            let hs: Vec<_> = (0..p.n).map(|i| s.spawn(move || net.call(i, &Msg::new("DESCRIBE zkp://net/")).and_then(|r| num(&r, "epoch").ok()))).collect();
            hs.into_iter().filter_map(|h| h.join().unwrap()).filter(|e| *e < zk::EPOCHS).collect()
        });
        if v.len() < p.strong() { return Err(bad("504 NO_ANSWER")); }
        v.sort();
        self.epoch = self.epoch.max(v[v.len() / 2]);
        for i in 0..self.resv.len() { if self.expired(&self.resv[i]) { self.resv[i].done = true; } }
        Ok(self.epoch)
    }
    /// The smallest free slot that covers `amount`: (reservation, slot). Large slots are left for large amounts.
    pub fn slot_for(&self, amount: u64) -> Option<(usize, usize)> {
        let all = self.resv.iter().enumerate().filter(|(_, v)| !v.done).flat_map(|(r, v)| (0..zk::SLOTS).filter(|i| !v.slots[*i].used).map(move |i| (zk::weight(v.w, i), r, i)));
        all.filter(|x| x.0 >= amount).min().map(|x| (x.1, x.2))
    }
    /// Pays `amount` units of the slot to `bill` and puts the rest in our own `inbox` as change. Returns the certificate to hand to the receiver over a private channel.
    pub fn pay(&mut self, net: &dyn Net, p: &Params, ri: usize, i: usize, bill: &str, amount: u64, leaves: &[Fr], accepted: &mut dyn FnMut()) -> Result<Msg, Fail> {
        let zone = self.resv[ri].zone;
        let to: Vec<_> = (0..p.n).filter(|i| zone >> i & 1 == 1).collect();
        self.pay_to(net, p, ri, i, bill, amount, leaves, &to, accepted)
    }
    /// Chooses the targets by hand; only for testing and simulating attacks.
    pub fn pay_to(&mut self, net: &dyn Net, p: &Params, ri: usize, i: usize, bill: &str, amount: u64, leaves: &[Fr], to: &[usize], accepted: &mut dyn FnMut()) -> Result<Msg, Fail> {
        let (nf, w, zone) = (self.resv_nf(ri, i), zk::weight(self.resv[ri].w, i), self.resv[ri].zone);
        self.pay_with(net, p, nf, w, zone, bill, amount, |me, event| Ok(me.spend_to(net, p, ri, i, event, leaves, to, accepted)?.sigs))
    }
    /// `RUN`: tries for free first. If at least one honest relay asks for a fee (more than `f` answers `402`), burns it from slot `ri`/`i` and resends;
    /// malicious relays cannot force a fee by themselves, and the amount they ask for is ignored. Calling again with the same result and slot does not pay twice.
    pub fn run(&mut self, net: &dyn Net, p: &Params, c: &run::Claimed, vk: &[u8], proof: &[u8], more: &[(&str, &str)], (ri, i): (usize, usize), leaves: &[Fr]) -> Result<Msg, Fail> {
        let send = |more: &[(&str, &str)]| run::run_with(net, p, vk, proof, c.until, &c.nul, &c.data, &c.once, more);
        let e = match send(more) { Ok(m) => return Ok(m), Err(e) => e };
        if e.0.iter().filter(|m| m.head.starts_with("402 FEE")).count() <= p.f { return Err(e); }
        let slip = self.pay(net, p, ri, i, &fr(c.fee_bill()), c.price(p), leaves, &mut || ())?;
        let fee = run::fee_text(&slip).map_err(|e| Fail(vec![Msg::new(&e)]))?;
        send(&[more, &[("fee", &fee)]].concat())
    }
    /// Splits `w` units with value `nf` between `bill` and ourselves; `send` gets the event approved.
    fn pay_with(&mut self, net: &dyn Net, p: &Params, nf: Fr, w: u64, zone: u64, bill: &str, amount: u64, send: impl FnOnce(&mut Self, &str) -> Result<Vec<(usize, String)>, Fail>) -> Result<Msg, Fail> {
        let x1 = unfr(bill).filter(|_| amount >= 1 && amount <= w && w <= 1 << 40).ok_or_else(|| Fail(vec![Msg::new("400 BAD payment")]))?;
        let base = zk::change_rho(self.sk, nf);
        let rho = if p.k(zone.count_ones() as usize) == 1 { self.zone_rho(base, zone) } else { base }; // so that the change can be spent directly too
        let t1 = zk::share_blind(self.sk, nf, Fr::from(0u64));
        let t2 = zk::share_blind(self.sk, nf, zk::share(x1, amount, t1));
        let sp = zk::Split { x: [x1, zk::invoice(self.sk, rho)], a: [amount, w - amount], t: [t1, t2], s: zk::blind(self.sk, nf) };
        let u = sp.public();
        let t = sp.t;
        // The split proof is made while the approvals are on their way.
        let (d, pf) = std::thread::scope(|s| {
            let pf = s.spawn(|| hex(&zk::prove(zk::k_split(), sp)));
            let d = send(self, &format!("pay|{}", fr(zk::split(u[0], u[1]))));
            (d, pf.join().unwrap())
        });
        let mut sigs = d?;
        sigs.sort();
        let c = Msg::new("CERT zkp://net/slot").with("kind", "PAID").with("nf", fr(nf)).with("l1", fr(u[0])).with("l2", fr(u[1])).with("vc", fr(u[2])).with("split", pf)
            .with("zone", zone.to_string()).with("cert", cert(&sigs));
        // The same messages go out even if the change is zero: otherwise the relay would learn that the payment equals the value of the right.
        match self.keep(net, p, &c, zk::Note { nf, rho, a: w - amount, t: t[1], path: None }, true) {
            Err(e) if e.0[0].head != "409 ALREADY_ACCEPTED" => return Err(e),
            _ => () // a repeated payment: the change is already stored, the certificate is returned again
        }
        Ok(c.with("invoice", bill).with("amount", amount.to_string()).with("blind", fr(t[0])))
    }
    /// Checks and spreads the certificate and keeps the note for collection. Returns the note's amount.
    fn keep(&mut self, net: &dyn Net, p: &Params, m: &Msg, note: zk::Note, change: bool) -> Result<u64, Fail> {
        let bad = |s: &str| Fail(vec![Msg::new(s)]);
        if m.get("kind") != Ok("PAID") { return Err(bad("400 BAD kind")); }
        let (c, leaves) = p.cert_leaf(m).map_err(|e| bad(&e))?;
        let (leaf, got) = (note.leaf(self.sk), note.a);
        // the amount must open one of the shares the relays approved
        if !leaves.contains(&(CLOSED, leaf)) || got == 0 && !change { return Err(bad("403 WRONG_AMOUNT")); }
        if !self.accepted.insert(fr(leaf)) { return Err(bad("409 ALREADY_ACCEPTED")); }
        let was = self.inbox.clone();
        if got > 0 { self.inbox.push((note, leaf)); }
        if p.seals.is_some() { self.owed.insert(fr(leaf), CLOSED); }
        for (_, l) in leaves { self.pool.insert(fr(l), c.clone()); }
        if let Err(e) = self.note_down() { self.accepted.remove(&fr(leaf)); self.owed.remove(&fr(leaf)); self.inbox = was; return Err(e); }
        collect(net, p, &(0..p.n).collect::<Vec<_>>(), &c, "");
        self.seal_now(net, p, &[(CLOSED, leaf)]);
        Ok(got)
    }
    /// Receiver: checks the payer's certificate (the result of `pay`). Once it returns Ok the payment is final: every copy with q approvals is backed by locked funds,
    /// so a double spend by the payer does not hurt the receiver. Returns the amount received; slot value and change stay hidden. Spreads and stores the certificate.
    pub fn accept(&mut self, net: &dyn Net, p: &Params, m: &Msg) -> Result<u64, Fail> {
        let bad = |e: String| Fail(vec![Msg::new(&e)]);
        let rho = *self.invoices.get(m.get("invoice").map_err(bad)?).ok_or_else(|| bad("404 NOT_MY_INVOICE".into()))?;
        let note = zk::Note { nf: m.fr("nf").map_err(bad)?, rho, a: num(m, "amount").map_err(bad)?, t: m.fr("blind").map_err(bad)?, path: None };
        self.keep(net, p, m, note, false)
    }
    /// Relays delete old list entries. Submits the certificates of uncollected payments again; there is no time limit.
    /// As when a certificate is first submitted, the sender's network address may be linked to the payment.
    pub fn relist(&self, net: &dyn Net, p: &Params) {
        let half = self.passes.iter().filter(|(_, x)| x.event.is_some() && !x.done).map(|(l, _)| l.clone()); // an unfinished PASS needs the list too
        for l in self.inbox.iter().map(|x| fr(x.1)).chain(half) { if let Some(c) = self.pool.get(&l) { collect(net, p, &(0..p.n).collect::<Vec<_>>(), c, ""); } }
    }
    /// Adds at most 8 listed payments to the account; opens one if missing (`fee` is deducted). Returns the amount added to the balance.
    pub fn claim(&mut self, net: &dyn Net, p: &Params, closed: &[Fr]) -> Result<u64, Fail> {
        self.tune(p);
        if !self.inbox.iter().any(|x| self.shown(closed, x.1)) { return Err(Fail(vec![Msg::new("402 TOO_FEW_PAYMENTS")])); }
        self.claim_or_idle(net, p, closed)
    }
    /// Called on a fixed schedule; every call sends exactly one CLAIM and one ROLL, even with nothing to do. So the visible traffic of the account
    /// does not depend on whether the user received or spent payments. Takes ready payments, releases the first closed reservation, and
    /// opens a new one for `zone` if the balance allows. BURN should have been done earlier, at an unrelated moment. Returns the opened leaf.
    /// `zone` is always a zone from the menu, even if the balance is too low: it sets the kind of the fake closing.
    pub fn beat(&mut self, net: &dyn Net, p: &Params, zone: u64, leaves: &[Fr], closed: &[Fr]) -> Result<Option<Fr>, Fail> {
        // An unfinished step completes first; if it was a CLAIM it is this beat's CLAIM, if it was a ROLL the beat is done.
        let half = self.pending.as_ref().map(|s| s.r.is_some());
        self.tune(p);
        self.resume(net, p)?;
        if half == Some(true) { return Ok(None); }
        if half.is_none() { self.claim_or_idle(net, p, closed)?; }
        let old = self.resv.iter().position(|v| !v.done && !self.expired(v) && self.shown(leaves, v.r) && self.refund(p, v) > 0 && self.fully_closed(v, closed));
        let credit = old.map_or(0, |i| self.refund(p, &self.resv[i]));
        let like = zone;
        let zone = if self.b + credit >= p.k(zone.count_ones() as usize) * zk::total(self.packed()) { zone } else { 0 };
        let (_, leaf) = self.roll_like(net, p, old, zone, like, leaves, closed)?;
        Ok((zone != 0).then_some(leaf))
    }
    /// Are all slots of the reservation settled and their evidence in the list? Releasing while some are missing would burn the remaining refund.
    fn fully_closed(&self, v: &Resv, closed: &[Fr]) -> bool { !self.padding_owed(v) && self.closing(v).into_iter().all(|l| l.is_some_and(|l| self.shown(closed, l))) }
    fn refund(&self, p: &Params, v: &Resv) -> u64 {
        let k = p.k(v.s());
        (0..zk::SLOTS).map(|i| zk::weight(v.w, i) * match v.batch {
            Some(real) => k * real[i] as u64,
            None => v.slots[i].closed.map_or(0, |b| k - 1 + b as u64),
        }).sum()
    }
    fn claim_or_idle(&mut self, net: &dyn Net, p: &Params, closed: &[Fr]) -> Result<u64, Fail> {
        self.tune(p);
        let sealed = self.ring.is_some();
        let closed = if sealed { &[][..] } else { closed };
        let (mut pay, took): (Vec<_>, Vec<_>) = self.inbox.iter().filter_map(|(n, l)| {
            if !self.shown(closed, *l) { return None; }
            let path = if sealed { zk::Path::empty() } else { zk::tree(closed, closed.iter().position(|c| c == l)).1 };
            Some((zk::Note { path: Some(path), ..n.clone() }, *l))
        }).take(zk::CLAIMS).unzip();
        let fee = if self.fresh { p.fee } else { 0 };
        if pay.iter().map(|n| n.a).sum::<u64>() < fee { return Err(Fail(vec![Msg::new("402 TOO_FEW_PAYMENTS")])); }
        pay.resize_with(zk::CLAIMS, || zk::Note { nf: Fr::rand(&mut OsRng), rho: Fr::rand(&mut OsRng), a: 0, t: Fr::rand(&mut OsRng), path: None });
        let c = zk::Claim { sk: self.sk, b: self.b, r0: self.r, r1: Fr::rand(&mut OsRng), open: self.fresh, fee: p.fee, root: zk::tree(closed, None).0, cs: Fr::rand(&mut OsRng), pay };
        let u = c.public();
        let sigma = frs(&u[6..]);
        let m = Msg::new("CLAIM zkp://net/state").with("acct", fr(u[0])).with("old", fr(u[1])).with("new", fr(u[2])).with("sigma", sigma.clone()).with("seq", (self.seq + 1).to_string());
        let m = if let Some(s) = &self.ring {
            let mut seals = took.iter().map(|l| self.sealed(*l)).collect::<Result<Vec<_>, _>>()?;
            seals.resize(zk::CLAIMS, attest::blank());
            m.with("proof", hex(&zk::prove(attest::k_claim_sealed(), ClaimSealed { s: c.clone(), seals, ring: s.ring.clone() })))
        } else { m.with("com", fr(u[3])).with("proof", hex(&zk::prove(zk::k_claim(), c.clone()))) };
        let add = c.credit() - fee;
        self.step(net, p, Step { m, hidden: if sealed { vec![] } else { vec![(CLOSED, c.root, c.cs)] }, sets: if sealed { vec![] } else { vec![Set::new(CLOSED, closed)] }, new: u[2], r: None, sigma, b1: self.b + add, r1: c.r1, resv: None, old: None, took, roll: None })?;
        Ok(add)
    }
    /// Closes without opening a new one.
    pub fn settle(&mut self, net: &dyn Net, p: &Params, ri: usize, leaves: &[Fr], closed: &[Fr]) -> Result<u64, Fail> {
        Ok(self.roll(net, p, Some(ri), 0, leaves, closed)?.0)
    }
}
pub fn roll_msg(c: &zk::Roll, seq: u64) -> Msg {
    let (mode, key) = match c.fin { zk::Fin::Batch(..) => ("BATCH", zk::k_roll_batch()), _ => ("SLOTS", zk::k_roll_slots()) };
    let u = c.public();
    Msg::new("ROLL zkp://net/state").with("acct", fr(u[0])).with("old", fr(u[1])).with("new", fr(u[2])).with("r", fr(u[3])).with("sigma", fr(u[4]))
        .with("rcom", fr(u[5])).with("com", fr(u[6])).with("mode", mode).with("now", c.now.to_string()).with("seq", seq.to_string()).with("proof", hex(&zk::prove(key, c.clone())))
}
/// Adds proofs that the hidden roots are in the `anchors` list. Done when sending; the step itself may be old.
pub fn freshen(m: &Msg, hidden: &[(Kind, Fr, Fr)], anchors: &[Fr]) -> Result<Msg, Fail> {
    let mut m = m.clone().with("acc", fr(zk::tree(anchors, None).0));
    for &(kind, root, s) in hidden {
        let i = anchors.iter().position(|a| *a == zk::anchor(kind, root)).ok_or_else(|| bad("412 ROOT_NOT_LISTED"))?;
        let (acc, path) = zk::tree(anchors, Some(i));
        m = m.with(if kind == CLOSED { "fresh" } else { "rfresh" }, hex(&zk::prove(zk::k_fresh(), zk::Fresh { kind, root, s, acc, path })));
    }
    Ok(m)
}
fn attach(m: &Msg, hidden: &[(Kind, Fr, Fr)], below: &[Set], anchors: Option<&[Fr]>) -> Result<(Msg, Vec<Set>), Fail> {
    if hidden.is_empty() { return Ok((m.clone(), vec![])); } // without a list
    let own: Vec<_> = hidden.iter().map(|h| zk::anchor(h.0, h.1)).collect();
    let (list, below) = match anchors { Some(l) => (l, &[][..]), None => (&own[..], below) };
    Ok((freshen(m, hidden, list)?, below.iter().cloned().chain([Set::new(ROOTS, list)]).collect()))
}
/// The part of an account step that can be sent. The only secret in it is which roots were used.
#[derive(Clone)]
pub struct Wire { pub m: Msg, hidden: Vec<(Kind, Fr, Fr)>, sets: Vec<Set>, new: Fr, r: Option<Fr>, sigma: String, pub acct: String, pub seq: u64 }
/// `step` stays with the user: it carries the secrets of the new state.
#[derive(Clone)]
pub struct Parcel { pub wire: Wire, step: Step }
impl Wire {
    /// `anchors`: the shared list of roots. If given, no relay sees which roots were used.
    /// Gets the step approved and spreads its certificate. Known certificates are sent first for relays that fell behind.
    /// A custodian asks for tokens like a user and discards them: otherwise the form of `ROLL` would show that the user is offline.
    pub fn send(&self, net: &dyn Net, p: &Params, certs: &[Msg], pool: &HashMap<String, Msg>, anchors: Option<&[Fr]>) -> Result<Msg, Fail> {
        let desk = Desk::new(net, p, num(&self.m, "now").unwrap_or(0), None, true);
        let c = self.submit(&desk, p, certs, pool, anchors)?;
        if let (Some(s), Some(r)) = (&p.seals, self.r) { let _ = joint_seal(net, p, s, RESERVED, r); } // the user asks too; the signature is for padding and is discarded
        Ok(c)
    }
    fn submit(&self, net: &dyn Net, p: &Params, certs: &[Msg], pool: &HashMap<String, Msg>, anchors: Option<&[Fr]>) -> Result<Msg, Fail> {
        let (m, sets) = attach(&self.m, &self.hidden, &self.sets, anchors)?;
        let (m, sets) = (&stamp(m, WORK), &sets);
        let stmt = step_stmt(&self.acct, self.seq, &fr(self.new), &self.r.map_or("-".into(), fr), &self.sigma);
        let all: Vec<_> = (0..p.n).collect();
        let (mut ok, mut bad) = collect(net, p, &all, m, &stmt);
        if ok.len() < p.strong() && bad.iter().any(|b| b.head == "412 UNKNOWN_ROOT") {
            for s in sets { s.upload(net, &all); }
            (ok, bad) = collect(net, p, &all, m, &stmt);
        }
        // Sending certificates does not fix these; on 429 the step waits and `resume` sends the same one later.
        if ok.len() < p.strong() && bad.iter().any(|b| b.head != "409 ALREADY_SETTLED" && !b.head.starts_with("429")) {
            for c in certs { collect(net, p, &all, c, ""); }
            // Either the certificates of everyone in the lists or none: an incomplete pool would show which ones are mine.
            let need: Vec<_> = if anchors.is_some() { sets } else { &self.sets }.iter().flat_map(|s| &s.leaves).map(|l| pool.get(&fr(*l))).collect();
            if need.iter().any(|c| c.is_none()) { return Err(Fail(vec![Msg::new("412 INCOMPLETE_POOL")])); }
            for c in need.into_iter().flatten() { collect(net, p, &all, c, ""); }
            for s in sets { s.upload(net, &all); }
            ok = collect(net, p, &all, m, &stmt).0;
        }
        if ok.len() < p.strong() { return Err(Fail(bad)); }
        let c = Msg::new("CERT zkp://net/state").with("kind", if self.r.is_some() { "ROLL" } else { "CLAIM" }).with("acct", self.acct.clone()).with("seq", self.seq.to_string())
            .with("new", fr(self.new)).with("sigma", self.sigma.clone()).with("cert", cert(&ok));
        let c = if let Some(r) = self.r { c.with("r", fr(r)) } else { c };
        collect(net, p, &all, &c, "");
        Ok(c)
    }
}
pub struct Pending { pub ri: usize, pub i: usize, pub m: Msg, pub stmt: String, pub x: Fr, pub sigs: Vec<(usize, String)>, pub sets: Vec<Set> }
