//! Anonymous priority token: whoever makes a valid account step can move one request ahead while a relay is full.
//! The relay cannot see the token when issuing it and cannot tell whom it was given to when it is used. The construction is the POPRF of RFC 9497 (3HashSDHI), but
//! it does not follow the standard's byte format; the idea is known from Privacy Pass and is not a novelty. The key is fixed in the network definition and every answer is proven:
//! this keeps a relay from marking tokens with a key made for one person.
use crate::{client::Net, gate::*, relay::{num, Params}, wire::*};
use curve25519_dalek::{constants::RISTRETTO_BASEPOINT_POINT as G, ristretto::{CompressedRistretto, RistrettoPoint}, scalar::Scalar, traits::{Identity, VartimeMultiscalarMul}};
use ed25519_dalek::SigningKey;
use sha2::{Digest, Sha256, Sha512};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Mutex;

/// Tokens earned by one account step: eight payments and their certificates.
pub const BATCH: usize = 16;
/// An account receives tokens at most this many times per epoch.
pub const TIMES: u32 = 8;
/// Level of a request with a token; no stamp can exceed it (at most 64 zero bits are counted).
pub const FIRST: u32 = 65;

fn wide(tag: &str, parts: &[&[u8]]) -> [u8; 64] {
    let mut h = Sha512::new();
    for p in [&[tag.as_bytes()], parts].concat() { h.update((p.len() as u64).to_le_bytes()); h.update(p); }
    h.finalize().into()
}
fn scalar(tag: &str, parts: &[&[u8]]) -> Scalar { Scalar::from_bytes_mod_order_wide(&wide(tag, parts)) }
fn point(b: &[u8]) -> Option<RistrettoPoint> { CompressedRistretto::from_slice(b).ok()?.decompress().filter(|p| *p != RistrettoPoint::identity()) }
fn input(t: &Id) -> RistrettoPoint { RistrettoPoint::from_uniform_bytes(&wide("zkp-token-v1|input", &[t])) }
fn info(period: u64) -> Scalar { scalar("zkp-token-v1|epoch", &[&period.to_le_bytes()]) }
fn secret(k: &SigningKey) -> Scalar { scalar("zkp-token-v1|key", &[k.as_bytes()]) }
pub fn public(k: &SigningKey) -> Id { (secret(k) * G).compress().to_bytes() }
fn random() -> Scalar { let mut b = [0; 64]; rand::RngCore::fill_bytes(&mut rand::rngs::OsRng, &mut b); Scalar::from_bytes_mod_order_wide(&b) }
fn mac(n: &RistrettoPoint, period: u64, m: &Msg) -> Id { Sha256::new().chain_update(b"zkp-token-v1|request").chain_update(n.compress().as_bytes()).chain_update(period.to_le_bytes()).chain_update(body(m)).finalize().into() }
/// The sum and challenge that show in one proof that all answers were given with the same key
fn mix(tk: &RistrettoPoint, b: &[RistrettoPoint], z: &[RistrettoPoint]) -> (RistrettoPoint, RistrettoPoint) {
    let all: Vec<u8> = [tk].into_iter().chain(b).chain(z).flat_map(|p| p.compress().to_bytes()).collect();
    let seed = wide("zkp-token-v1|seed", &[&all]);
    let d: Vec<_> = (0..b.len() as u64).map(|i| scalar("zkp-token-v1|weight", &[&seed, &i.to_le_bytes()])).collect();
    (RistrettoPoint::vartime_multiscalar_mul(&d, b), RistrettoPoint::vartime_multiscalar_mul(&d, z))
}
fn ask(tk: &RistrettoPoint, b: &RistrettoPoint, z: &RistrettoPoint, r1: &RistrettoPoint, r2: &RistrettoPoint) -> Scalar {
    let v: Vec<u8> = [tk, b, z, r1, r2].iter().flat_map(|p| p.compress().to_bytes()).collect();
    scalar("zkp-token-v1|challenge", &[&v])
}

fn prove(t: &Scalar, b: &[RistrettoPoint], z: &[RistrettoPoint]) -> String {
    let (tk, (bb, zz), r) = (t * G, mix(&(t * G), b, z), random());
    let c = ask(&tk, &bb, &zz, &(r * G), &(r * zz));
    hex(&[c.to_bytes(), (r - c * t).to_bytes()].concat())
}

/// The relay's side. Used tokens are kept in memory: a restarted relay forgets them (unexpired ones pass once more).
pub struct Till { k: Scalar, used: Mutex<BTreeMap<u64, HashSet<Id>>> }
impl Till {
    pub fn new(k: &SigningKey) -> Self { Till { k: secret(k), used: Default::default() } }
    fn key(&self, period: u64) -> Option<Scalar> { let t = self.k + info(period); (t != Scalar::ZERO).then_some(t) }
    /// `tblind`: 16 blinded points. Answer: the points times `1/(k+epoch)`, and the proof.
    pub fn grant(&self, m: &Msg) -> Option<(String, String)> {
        let (t, b) = (self.key(num(m, "tperiod").ok()?)?, points(m.get("tblind").ok()?)?);
        let inv = t.invert();
        let z: Vec<_> = b.iter().map(|p| p * inv).collect();
        Some((z.iter().map(|p| hex(p.compress().as_bytes())).collect::<Vec<_>>().join(","), prove(&t, &b, &z)))
    }
    /// Level of the request: `FIRST` if it has a valid unused token, otherwise its stamp. Both are consumed here.
    pub fn level(&self, g: &Gate, m: &Msg, epoch: u64) -> u32 { if self.redeem(m, epoch).is_some() { FIRST } else { g.once(m) } }
    fn redeem(&self, m: &Msg, epoch: u64) -> Option<()> {
        let mut f = m.get("pass").ok()?.split(',');
        let (p, t, tag) = (f.next()?.parse::<u64>().ok()?, id(f.next()?)?, id(f.next()?)?);
        if p + 1 < epoch || p > epoch + 1 || self.used.lock().unwrap().get(&p).is_some_and(|u| u.contains(&t)) { return None; }
        let same = |x: &Id| Sha256::digest(x);
        if same(&mac(&(input(&t) * self.key(p)?.invert()), p, m)) != same(&tag) { return None; }
        let mut u = self.used.lock().unwrap();
        while u.first_key_value().is_some_and(|x| x.0 + 1 < epoch) { u.pop_first(); }
        u.entry(p).or_default().insert(t).then_some(())
    }
}
fn id(s: &str) -> Option<Id> { if s.len() != 64 { return None; } unhex(s)?.try_into().ok() }
fn points(s: &str) -> Option<Vec<RistrettoPoint>> {
    if s.len() != BATCH * 65 - 1 { return None; }
    let v: Option<Vec<_>> = s.split(',').map(|x| point(&id(x)?)).collect();
    v.filter(|v| v.len() == BATCH)
}

/// A token passes once at each relay. The client puts it in a single request (the same one on retry): in two requests it would link them.
#[derive(Clone)]
pub struct Token { t: Id, pub period: u64, n: HashMap<usize, RistrettoPoint> }

/// The path of a single request. If the relay is full (`503 BUSY`) it retries once with a token; for `ROLL` it asks for new tokens.
pub struct Desk<'a> { net: &'a dyn Net, p: &'a Params, pub token: Option<Token>, /** the request the token was put in */ shown: Mutex<Option<Id>>, period: u64, asked: Vec<(Id, Scalar)>, blind: String, got: Mutex<HashMap<usize, Vec<RistrettoPoint>>> }
impl<'a> Desk<'a> {
    pub fn new(net: &'a dyn Net, p: &'a Params, period: u64, token: Option<Token>, more: bool) -> Self {
        let asked: Vec<_> = (0..if more && p.tokens.len() == p.n { BATCH } else { 0 }).map(|_| (random().to_bytes(), random())).collect();
        let blind = asked.iter().map(|(t, r)| hex((r * input(t)).compress().as_bytes())).collect::<Vec<_>>().join(",");
        Desk { net, p, token, shown: Default::default(), period, asked, blind, got: Default::default() }
    }
    /// Checks the answer: if the relay used a key other than the one in the network definition, its tokens are dropped.
    fn open(&self, i: usize, r: &Msg) -> Option<Vec<RistrettoPoint>> {
        let (z, pf) = (points(r.get("eval").ok()?)?, unhex(r.get("dleq").ok()?)?);
        if pf.len() != 64 { return None; }
        let num = |b: &[u8]| Option::<Scalar>::from(Scalar::from_canonical_bytes(b.try_into().unwrap()));
        let (c, s, tk) = (num(&pf[..32])?, num(&pf[32..])?, info(self.period) * G + point(&self.p.tokens[i])?);
        let b: Vec<_> = self.asked.iter().map(|(t, r)| r * input(t)).collect();
        let (bb, zz) = mix(&tk, &b, &z);
        if ask(&tk, &bb, &zz, &(s * G + c * tk), &(s * zz + c * bb)) != c { return None; }
        Some(z.iter().zip(&self.asked).map(|(z, (_, r))| z * r.invert()).collect())
    }
    /// (the old token if unused, the new tokens)
    pub fn done(self) -> Vec<Token> {
        let (got, seen) = (self.got.into_inner().unwrap(), self.shown.into_inner().unwrap().is_some());
        let old = self.token.filter(|_| !seen);
        old.into_iter().chain(self.asked.iter().enumerate().filter(|_| !got.is_empty()).map(|(k, (t, _))| Token { t: *t, period: self.period, n: got.iter().map(|(i, v)| (*i, v[k])).collect() })).collect()
    }
}
impl Net for Desk<'_> {
    fn call(&self, i: usize, m: &Msg) -> Option<Msg> {
        let ask = !self.asked.is_empty() && m.head.starts_with("ROLL ");
        let m = if ask { m.clone().with("tblind", &self.blind).with("tperiod", self.period.to_string()) } else { m.clone() };
        let mut r = self.net.call(i, &m)?;
        if r.head.starts_with("503 BUSY ") && !m.head.starts_with("SET ") {
            if let Some((t, n)) = self.token.as_ref().and_then(|t| Some((t, t.n.get(&i)?))) {
                let b = body(&m);
                if *self.shown.lock().unwrap().get_or_insert(b) == b { r = self.net.call(i, &m.clone().with("pass", format!("{},{},{}", t.period, hex(&t.t), hex(&mac(n, t.period, &m)))))?; }
            }
        }
        if ask { if let Some(v) = self.open(i, &r) { self.got.lock().unwrap().insert(i, v); } }
        Some(r)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    /// Even if a malicious relay that knows its key marks a single token and regenerates the proof accordingly, the client drops them all.
    #[test]
    fn marking_any_single_token_breaks_the_proof() {
        struct Off;
        impl Net for Off { fn call(&self, _: usize, _: &Msg) -> Option<Msg> { None } }
        let k = SigningKey::from_bytes(&[1; 32]);
        let p = Params { n: 1, f: 0, q: 1, cap: 2, fee: 1, seals: None, keys: vec![k.verifying_key()], genesis: Default::default(), tokens: vec![public(&k)] };
        let d = Desk::new(&Off, &p, 3, None, true);
        let (t, b) = (Till::new(&k).key(3).unwrap(), points(&d.blind).unwrap());
        let z: Vec<_> = b.iter().map(|b| b * t.invert()).collect();
        let answer = |z: &[RistrettoPoint]| d.open(0, &Msg::new("200 ACK").with("eval", z.iter().map(|p| hex(p.compress().as_bytes())).collect::<Vec<_>>().join(",")).with("dleq", prove(&t, &b, z)));
        assert!(answer(&z).is_some());
        for i in 0..BATCH { let mut z = z.clone(); z[i] += G; assert!(answer(&z).is_none(), "{i}"); }
        let mut two = z.clone(); two[4] += G; two[9] -= G; // two marks cancelling each other
        assert!(answer(&two).is_none());
    }
}
