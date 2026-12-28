//! Gate for heavy work (proofs, signatures, list hashes): a limited number of jobs at once; under load, whoever carries more work goes first.
//! Asks for no identity. The stamp is bound to every field except the event, so it can be prepared before the event.
use crate::wire::*;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::cmp::Reverse;
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

/// The stamp everyone uses (zero bits). A client choosing differently gives itself away.
pub const WORK: u32 = 18;
/// The highest level a client climbs to at a relay's request: a malicious relay cannot demand endless work.
pub const MAX_WORK: u32 = 22;
const QUEUE: usize = 256;
const SEEN: usize = 8192;
/// This many used stamps are remembered (~60 MB at worst). Beyond that the oldest is forgotten: reusing one takes solving that many stamps.
const USED: usize = 1 << 20;
const WAIT: Duration = Duration::from_secs(5);
pub type Id = [u8; 32];

/// The whole request except the event, stamp and token fields
pub(crate) fn body(m: &Msg) -> Id {
    let mut h = Sha256::new();
    h.update(b"zkp-v0|WORK|");
    h.update(m.head.as_bytes());
    for (k, v) in m.f.iter().filter(|(k, _)| !["event", "evsig", "work", "pass", "tblind", "tperiod"].contains(&k.as_str())) {
        for s in [k, v] { h.update((s.len() as u64).to_le_bytes()); h.update(s.as_bytes()); }
    }
    h.finalize().into()
}
fn zeros(b: &Id, nonce: u64) -> u32 {
    let d = Sha256::new().chain_update(b).chain_update(nonce.to_le_bytes()).finalize();
    u64::from_be_bytes(d[..8].try_into().unwrap()).leading_zeros()
}
pub fn effort(m: &Msg) -> u32 {
    m.get("work").ok().filter(|w| w.len() == 16 && w.bytes().all(|b| b.is_ascii_hexdigit())).and_then(|w| u64::from_str_radix(w, 16).ok()).map_or(0, |n| zeros(&body(m), n))
}
/// A stamp of at least `bits`. The start is random: consecutive numbers must not link two messages.
pub fn stamp(m: Msg, bits: u32) -> Msg {
    let b = body(&m);
    let mut n = rand::RngCore::next_u64(&mut rand::rngs::OsRng);
    while zeros(&b, n) < bits { n = n.wrapping_add(1); }
    m.with("work", format!("{n:016x}"))
}

type Key = (u32, Reverse<u64>);
#[derive(Default)]
struct St { slots: usize, free: usize, seq: u64, wait: BTreeMap<Key, Arc<Condvar>>, granted: HashSet<Key>, seen: HashMap<Id, Result<(), &'static str>>, order: VecDeque<Id> }
pub struct Gate { /** pending proofs that can be verified in a batch */ pub line: crate::batch::Line<crate::relay::Job>, st: Mutex<St>, used: Mutex<(HashSet<[u8; 16]>, VecDeque<[u8; 16]>)> }
pub struct Permit<'a>(&'a Gate);
impl Drop for Permit<'_> {
    fn drop(&mut self) {
        let mut s = self.0.st.lock().unwrap();
        match s.wait.pop_last() { Some((k, c)) => { s.granted.insert(k); c.notify_one(); } None => s.free += 1 } // the place is handed over directly
    }
}
fn busy(need: u32) -> String { format!("503 BUSY {}", need.max(WORK)) }
impl Gate {
    pub fn new(slots: usize) -> Self { Gate { line: Default::default(), st: Mutex::new(St { slots, free: slots, ..Default::default() }), used: Default::default() } }
    /// Level of the request's stamp; the same stamp does not count twice (zero). Otherwise one stamp would give endless priority to the same request: `NONCE` has no changing field,
    /// and a rejected `CERT` is not stored either. An honest client solves a new stamp after `503` anyway.
    pub fn once(&self, m: &Msg) -> u32 { self.once_within(m, USED) }
    pub fn once_within(&self, m: &Msg, most: usize) -> u32 {
        let e = effort(m);
        if e < WORK { return e; }
        let id: Id = Sha256::new().chain_update(body(m)).chain_update(m.get("work").unwrap().to_ascii_lowercase()).finalize().into();
        let (id, mut u) = (id[..16].try_into().unwrap(), self.used.lock().unwrap());
        if !u.0.insert(id) { return 0; }
        u.1.push_back(id);
        while u.1.len() > most { let old = u.1.pop_front().unwrap(); u.0.remove(&old); }
        e
    }
    pub fn free(&self) -> usize { self.st.lock().unwrap().free }
    /// If more than half the places are free no stamp is required; the rest are for stamped requests. Below `WORK` it does not wait and returns at once; the others wait by work, ties by arrival.
    pub fn enter(&self, e: u32) -> Result<Permit<'_>, String> {
        let mut s = self.st.lock().unwrap();
        if s.free > if e < WORK { s.slots / 2 } else { 0 } { s.free -= 1; return Ok(Permit(self)); }
        if e < WORK { return Err(busy(WORK)); }
        s.seq += 1;
        let (k, c, end) = ((e, Reverse(s.seq)), Arc::new(Condvar::new()), Instant::now() + WAIT);
        s.wait.insert(k, c.clone());
        if s.wait.len() > QUEUE { let (_, c) = s.wait.pop_first().unwrap(); c.notify_one(); }
        loop {
            if s.granted.remove(&k) { return Ok(Permit(self)); }
            let top = s.wait.last_key_value().map_or(e, |x| x.0 .0);
            if !s.wait.contains_key(&k) { return Err(busy(top + 1)); } // someone who gave more work took its place
            let now = Instant::now();
            if now >= end { s.wait.remove(&k); return Err(busy(top + 1)); }
            s = c.wait_timeout(s, end - now).unwrap().0;
        }
    }
    pub fn verdict(&self, id: &Id) -> Option<Result<(), &'static str>> { self.st.lock().unwrap().seen.get(id).copied() }
    /// The verdict must depend only on the content of `id`; otherwise a valid request would be rejected because of someone else's.
    pub fn learn(&self, id: Id, v: Result<(), &'static str>) {
        let mut s = self.st.lock().unwrap();
        if s.seen.insert(id, v).is_none() { s.order.push_back(id); }
        if s.order.len() > SEEN { let o = s.order.pop_front().unwrap(); s.seen.remove(&o); }
    }
}
