//! The wallet's file format. Holds everything needed for the money; what can be downloaded or recomputed (lists, prepared proofs, tokens) is not written.
//! Format: `ark-serialize` tuples. If a field is added, the version must go up, so that an old file is not misread.
use super::*;
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use std::time::{Duration, UNIX_EPOCH};

type PathT = (Vec<Fr>, u64);
type NoteT = (Fr, Fr, u64, Fr);
type SlotT = (bool, bool, Option<String>, Option<bool>);
type ResvT = ((Fr, Fr, u64, u64), Vec<SlotT>, Option<Vec<bool>>, bool);
type FinT = (Option<(Vec<bool>, PathT)>, Vec<Option<(PathT, bool)>>);
type RollT = (Vec<Fr>, Vec<u64>, bool, PathT, FinT);
type StepT = (String, Vec<(u8, Fr, Fr)>, Vec<(u8, Vec<Fr>)>, (Fr, Option<Fr>, String, u64, Fr), (Option<ResvT>, Option<u64>, Vec<Fr>, Option<RollT>));
type Notes = (Vec<(String, Fr)>, Vec<(NoteT, Fr)>, Vec<(String, (Fr, u64))>, Vec<(String, NoteT, Option<String>, bool)>, Vec<String>);
type All = ((Fr, u64, Fr, u64, u64), (bool, u64, bool, u64), (Vec<ResvT>, Option<StepT>), (Vec<String>, Vec<(String, String)>), (Notes, Vec<(String, u64)>, Vec<(String, (u64, String))>, Vec<(String, (u64, attest::Scalar, attest::Scalar))>));

fn path(p: &zk::Path) -> PathT { (p.sib.to_vec(), p.idx as u64) }
fn unpath(p: PathT) -> Option<zk::Path> { Some(zk::Path { sib: p.0.try_into().ok()?, idx: p.1 as usize }) }
fn note(n: &zk::Note) -> NoteT { (n.nf, n.rho, n.a, n.t) }
fn unnote((nf, rho, a, t): NoteT) -> zk::Note { zk::Note { nf, rho, a, t, path: None } }
fn resv(r: &Resv) -> ResvT { ((r.rid, r.r, r.zone, r.w), r.slots.iter().map(|s| (s.used, s.burning, s.event.clone(), s.closed)).collect(), r.batch.map(|b| b.to_vec()), r.done) }
fn unresv(((rid, r, zone, w), slots, batch, done): ResvT) -> Option<Resv> {
    if slots.len() != zk::SLOTS { return None; }
    Some(Resv { rid, r, zone, w, slots: slots.into_iter().map(|(used, burning, event, closed)| Slot { used, burning, event, closed, ready: None }).collect(), batch: match batch { None => None, Some(b) => Some(b.try_into().ok()?) }, done })
}
fn roll(c: &zk::Roll) -> RollT {
    let fin = match &c.fin { zk::Fin::Batch(b, p) => (Some((b.to_vec(), path(p))), vec![]), zk::Fin::Slots(v) => (None, v.iter().map(|x| x.as_ref().map(|(p, b)| (path(p), *b))).collect()) };
    (vec![c.sk, c.r0, c.r1, c.new_rid, c.rid, c.rroot, c.root, c.rs, c.cs], vec![c.b, c.new_zone, c.new_w, c.new_k, c.d, c.f, c.zone, c.w, c.k, c.now], c.live, path(&c.rpath), fin)
}
fn unroll((x, u, live, rpath, fin): RollT) -> Option<zk::Roll> {
    let ([sk, r0, r1, new_rid, rid, rroot, root, rs, cs], [b, new_zone, new_w, new_k, d, f, zone, w, k, now]) = (<[Fr; 9]>::try_from(x).ok()?, <[u64; 10]>::try_from(u).ok()?);
    let fin = match fin {
        (Some((b, p)), _) => zk::Fin::Batch(b.try_into().ok()?, unpath(p)?),
        (None, v) if v.len() == zk::SLOTS => zk::Fin::Slots(v.into_iter().map(|x| match x { None => Some(None), Some((p, b)) => Some(Some((unpath(p)?, b))) }).collect::<Option<_>>()?),
        _ => return None,
    };
    Some(zk::Roll { sk, b, r0, r1, new_rid, new_zone, new_w, new_k, d, f, live, rid, zone, w, k, rroot, rpath: unpath(rpath)?, root, fin, rs, cs, now })
}
fn step(s: &Step) -> StepT {
    (s.m.encode(), s.hidden.clone(), s.sets.iter().map(|s| (s.closed, s.leaves.clone())).collect(), (s.new, s.r, s.sigma.clone(), s.b1, s.r1),
        (s.resv.as_ref().map(resv), s.old.map(|o| o as u64), s.took.clone(), s.roll.as_ref().map(|r| roll(r))))
}
fn unstep((m, hidden, sets, (new, r, sigma, b1, r1), (rv, old, took, rl)): StepT) -> Option<Step> {
    Some(Step { m: Msg::parse(&m)?, hidden, sets: sets.iter().map(|(k, l)| Set::new(*k, l)).collect(), new, r, sigma, b1, r1,
        resv: match rv { None => None, Some(x) => Some(unresv(x)?) }, old: old.map(|o| o as usize), took, roll: match rl { None => None, Some(x) => Some(Box::new(unroll(x)?)) } })
}
impl Client {
    pub fn bytes(&self) -> Vec<u8> {
        let notes: Notes = (self.invoices.iter().map(|(k, v)| (k.clone(), *v)).collect(), self.inbox.iter().map(|(n, l)| (note(n), *l)).collect(), self.zoned.iter().map(|(k, v)| (k.clone(), *v)).collect(),
            self.passes.iter().map(|(k, x)| (k.clone(), note(&x.note), x.event.clone(), x.done)).collect(), self.accepted.iter().cloned().collect());
        let seen = self.seen.iter().map(|(k, t)| (k.clone(), t.duration_since(UNIX_EPOCH).map_or(0, |d| d.as_nanos() as u64))).collect();
        let all: All = ((self.sk, self.b, self.r, self.seq, self.epoch), (self.fresh, self.unit, self.geo, self.linger.as_secs()), (self.resv.iter().map(resv).collect(), self.pending.as_ref().map(step)),
            (self.certs.iter().map(Msg::encode).collect(), self.pool.iter().map(|(k, m)| (k.clone(), m.encode())).collect()), (notes, seen, self.bills.iter().map(|(k, v)| (k.clone(), v.clone())).collect(), self.seals.iter().map(|(k, s)| (k.clone(), (s.who, s.c, s.s))).collect()));
        let mut o = vec![];
        all.serialize_compressed(&mut o).unwrap();
        // a section added later (v0.91): missing from old files and treated as empty
        self.owed.iter().map(|(l, k)| (l.clone(), *k)).collect::<Vec<(String, u8)>>().serialize_compressed(&mut o).unwrap();
        o
    }
    pub fn from_bytes(mut b: &[u8]) -> Option<Client> {
        let ((sk, bal, r, seq, epoch), (fresh, unit, geo, linger), (rv, pending), (certs, pool), ((invoices, inbox, zoned, passes, accepted), seen, bills, seals)) = All::deserialize_compressed(&mut b).ok()?;
        let owed = if b.is_empty() { vec![] } else { Vec::<(String, u8)>::deserialize_compressed(&mut b).ok()? };
        if !b.is_empty() { return None; }
        Some(Client { sk, b: bal, r, seq, epoch, fresh, unit, geo, linger: Duration::from_secs(linger), resv: rv.into_iter().map(unresv).collect::<Option<_>>()?, pending: match pending { None => None, Some(s) => Some(unstep(s)?) },
            certs: certs.iter().map(|c| Msg::parse(c)).collect::<Option<_>>()?, pool: pool.into_iter().map(|(k, m)| Some((k, Msg::parse(&m)?))).collect::<Option<_>>()?,
            invoices: invoices.into_iter().collect(), inbox: inbox.into_iter().map(|(n, l)| (unnote(n), l)).collect(), zoned: zoned.into_iter().collect(),
            passes: passes.into_iter().map(|(k, n, event, done)| (k, Pass { note: unnote(n), ready: None, event, done })).collect(), accepted: accepted.into_iter().collect(),
            seen: seen.into_iter().map(|(k, t)| (k, UNIX_EPOCH + Duration::from_nanos(t))).collect(), bills: bills.into_iter().collect(), seals: seals.into_iter().map(|(k, (who, c, s))| (k, Seal { who, c, s })).collect(), owed: owed.into_iter().collect(), ..Client::new(0) })
    }
}
