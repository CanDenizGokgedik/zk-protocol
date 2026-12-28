//! Membership without a list: the relays' joint signature is verified inside the proof.
//!
//! Today a leaf is shown to be approved by its place in the shared list: the user waits for the list, and the list's state leaks. Here `f+1` relays that saw the full certificate
//! sign the leaf jointly; at least one is honest and does not sign without checking the certificate. The proof reveals neither the signature nor the signers.
//!
//! Signature: two-nonce multi-Schnorr (MuSig2 style) over Baby Jubjub; the client carries messages, relays do not talk. `Key::proof` shows that the secret of each key is known;
//! otherwise a malicious relay could pick a key that cancels the sum of the others. Verifying a signature inside a proof is known (PaxPay, Zef); nothing new is claimed.
#![allow(unexpected_cfgs)] // from ark_ff's derive macro
use crate::{relay::{CLOSED, RESERVED}, wire::*, zk::{self, h, hv, inp, Pass, Res, Spend, V}};
use ark_bn254::{Bn254, Fr, G1Projective};
use ark_ec::{twisted_edwards::{Affine, MontCurveConfig, Projective, TECurveConfig}, AffineRepr, CurveConfig, CurveGroup};
use ark_ff::{AdditiveGroup, BigInteger, Field, Fp256, MontBackend, MontConfig, MontFp, One, PrimeField, UniformRand, Zero};
use ark_groth16::Groth16;
use ark_r1cs_std::{alloc::AllocVar, boolean::Boolean, eq::EqGadget, fields::FieldVar, R1CSVar};
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystemRef};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use sha2::{Digest, Sha512};
use std::{collections::{HashMap, VecDeque}, sync::{Mutex, OnceLock}};

#[derive(MontConfig)]
#[modulus = "2736030358979909402780800718157159386076813972158567259200215660948447373041"]
#[generator = "31"]
pub struct ScalarConfig;
pub type Scalar = Fp256<MontBackend<ScalarConfig, 4>>;
/// `x^2 + y^2 = 1 + d x^2 y^2`; `d` is not a square, so the addition formula has no exceptions.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct Jub;
impl CurveConfig for Jub {
    type BaseField = Fr;
    type ScalarField = Scalar;
    const COFACTOR: &'static [u64] = &[8];
    const COFACTOR_INV: Scalar = MontFp!("2394026564107420727433200628387514462817212225638746351800188703329891451411");
}
impl TECurveConfig for Jub {
    const COEFF_A: Fr = MontFp!("1");
    const COEFF_D: Fr = MontFp!("9706598848417545097372247223557719406784115219466060233080913168975159366771");
    /// 8 times the point with the smallest suitable `y` = 3: it has no hidden chosen relation.
    const GENERATOR: Affine<Jub> = Affine::new_unchecked(MontFp!("4374551776512822890342636526327131023419023012910957416284164558473867186402"), MontFp!("18950597308922899508734255418393467380154095681512244002334855292397492297153"));
    type MontCurveConfig = Jub;
}
impl MontCurveConfig for Jub {
    const COEFF_A: Fr = MontFp!("168698");
    const COEFF_B: Fr = MontFp!("168700");
    type TECurveConfig = Jub;
}
pub type Point = Affine<Jub>;
type Proj = Projective<Jub>;
/// Most relays in a network
pub const MAX: usize = 64;
/// Number of challenge bits. The circuit only bounds the remaining 126 bits; a hash may have two decompositions, which at most doubles a forger's chance.
const CBITS: usize = 128;
const WINDOWS: usize = 84;

fn base() -> Proj { Jub::GENERATOR.into() }
fn scalar(dom: &str, parts: &[&[u8]]) -> Scalar {
    let mut d = Sha512::new_with_prefix(format!("zkp-attest-v1|{dom}|"));
    for p in parts { d.update((p.len() as u64).to_le_bytes()); d.update(p); }
    Scalar::from_le_bytes_mod_order(&d.finalize())
}
fn bytes(p: &Point) -> Vec<u8> { [fr(p.x), fr(p.y)].concat().into_bytes() }
/// Is it on the curve and in the prime-order subgroup? A small-order component would make the signature malleable.
pub fn sound(p: &Point) -> bool { p.is_on_curve() && !p.is_zero() && p.is_in_correct_subgroup_assuming_on_curve() }
/// The signed message: kind of certificate and leaf
pub fn message(kind: u8, leaf: Fr) -> Fr { h(25, &[(kind as u64).into(), leaf]) }
fn challenge(r: &Point, a: &Point, m: Fr) -> Scalar {
    let c = h(26, &[r.x, r.y, a.x, a.y, m]).into_bigint().to_bits_le();
    Scalar::from_le_bytes_mod_order(&<ark_ff::BigInt<4> as BigInteger>::from_bits_le(&c[..CBITS]).to_bytes_le())
}

/// The relay's signing key and its issued, still unused nonces. Nonces live only in memory and are used once: two signatures with one nonce would reveal the key.
/// The arithmetic is not constant time.
pub struct Key { x: Scalar, pub a: Point, open: Mutex<(HashMap<NonceId, [Scalar; 2]>, VecDeque<NonceId>)> }
/// Random and unpredictable: whoever knew it could waste the nonce and break someone else's session.
pub type NonceId = [u8; 16];
/// A relay's public nonces
pub type Nonce = [Point; 2];
/// At most this many unused nonces are kept; beyond that the oldest is dropped. Making a nonce takes about 0.3 ms, so flushing the whole table
/// takes seconds even on eight cores, while an honest session ends in one round trip.
pub const OPEN: usize = 1 << 16;
impl Key {
    pub fn new(seed: &[u8]) -> Key { let x = scalar("key", &[seed]); Key { x, a: (base() * x).into_affine(), open: Default::default() } }
    /// Derived from the relay's signing key: no separate secret is stored.
    pub fn of(k: &ed25519_dalek::SigningKey) -> Key { Key::new(&k.to_bytes()) }
    /// Proof of knowing the secret; stored with the key in the network file. `net`: the name the proof is bound to (in the payment network, the relay's public key).
    pub fn proof(&self, net: &str) -> (Scalar, Scalar) {
        let k = scalar("pop-nonce", &[&self.x.into_bigint().to_bytes_le(), net.as_bytes()]); // derived from the secret: the same identity always gives the same text
        let c = scalar("pop", &[net.as_bytes(), &bytes(&self.a), &bytes(&(base() * k).into_affine())]);
        (c, k + c * self.x)
    }
    pub fn nonce(&self) -> (NonceId, Nonce) { self.nonce_within(OPEN) }
    pub fn nonce_within(&self, most: usize) -> (NonceId, Nonce) {
        let k = [(); 2].map(|_| Scalar::rand(&mut rand::rngs::OsRng));
        let (r, id) = (k.map(|k| (base() * k).into_affine()), rand::random());
        let mut o = self.open.lock().unwrap();
        o.0.insert(id, k);
        o.1.push_back(id);
        while o.1.len() > most { let old = o.1.pop_front().unwrap(); o.0.remove(&old); }
        (id, r)
    }
    /// Checking the certificate of `m` is the caller's job. `who`: the signers; the relay computes the key sum from its own ring and does not take it from the client. `r`: nonce sums.
    pub fn sign(&self, id: NonceId, ring: &Ring, who: u64, r: &Nonce, m: Fr) -> Option<Scalar> {
        let k = self.open.lock().unwrap().0.remove(&id)?;
        let a = &ring.sum(who)?;
        if !ring.keys.iter().enumerate().any(|(i, k)| who >> i & 1 == 1 && *k == self.a) || !r.iter().all(sound) { return None; }
        let (b, c) = session(a, r, m);
        Some(k[0] + b * k[1] + c * self.x)
    }
}
/// The relay's identity in the network file: `public-key+signing-key,proof`. The proof is bound to the public key: someone else's signing key cannot be copied.
pub fn card(k: &ed25519_dalek::SigningKey) -> String {
    let (id, k) = (hex(k.verifying_key().as_bytes()), Key::of(k));
    let mut a = vec![];
    k.a.serialize_compressed(&mut a).unwrap();
    let (c, s) = k.proof(&id);
    format!("{id}+{}{}{}", hex(&a), hex_scalar(c), hex_scalar(s))
}
/// Returns the public key (text) and the signing key. A failing proof is rejected: a single malicious relay could otherwise sign alone using a key that cancels the others.
pub fn uncard(t: &str) -> Option<(&str, Point)> {
    let (id, x) = t.split_once('+')?;
    if x.len() != 192 || !x.is_ascii() { return None; }
    let a = Point::deserialize_compressed(&unhex(&x[..64])?[..]).ok()?;
    proven(id, &a, (unhex_scalar(&x[64..128])?, unhex_scalar(&x[128..])?)).then_some((id, a))
}
pub fn proven(net: &str, a: &Point, (c, s): (Scalar, Scalar)) -> bool {
    sound(a) && c == scalar("pop", &[net.as_bytes(), &bytes(a), &bytes(&(base() * s - *a * c).into_affine())])
}
fn point(r: &Nonce, b: Scalar) -> Point { (r[1] * b + r[0]).into_affine() }
fn session(a: &Point, r: &Nonce, m: Fr) -> (Scalar, Scalar) {
    let b = scalar("bind", &[&bytes(a), &bytes(&r[0]), &bytes(&r[1]), fr(m).as_bytes()]);
    (b, challenge(&point(r, b), a, m))
}
/// A session run by the client: the signers are fixed at the start. If one goes silent or signs wrongly, it restarts with fresh nonces and another set.
pub struct Session { who: Vec<(usize, Point, Nonce)>, pub a: Point, pub r: Nonce, pub m: Fr }
/// Joint signature: the signers and `(c, s)`
#[derive(Clone, Debug, PartialEq)]
pub struct Seal { pub who: u64, pub c: Scalar, pub s: Scalar }
impl Session {
    pub fn new(who: Vec<(usize, Point, Nonce)>, m: Fr) -> Session {
        let a = who.iter().fold(Proj::zero(), |t, w| t + w.1).into_affine();
        let r = [0, 1].map(|k| who.iter().fold(Proj::zero(), |t, w| t + w.2[k]).into_affine());
        Session { who, a, r, m }
    }
    /// Checks the share: a lying relay is identified by name.
    pub fn check(&self, i: usize, s: Scalar) -> bool {
        let (b, c) = session(&self.a, &self.r, self.m);
        self.who.iter().find(|w| w.0 == i).is_some_and(|w| base() * s == w.1 * c + point(&w.2, b))
    }
    pub fn finish(&self, parts: &[(usize, Scalar)]) -> Option<Seal> {
        if parts.len() != self.who.len() || !self.who.iter().all(|w| parts.iter().any(|p| p.0 == w.0 && self.check(p.0, p.1))) { return None; }
        Some(Seal { who: self.who.iter().map(|w| 1 << w.0).sum(), c: session(&self.a, &self.r, self.m).1, s: parts.iter().map(|p| p.1).sum() })
    }
}

/// The network's signing keys and the number of signatures needed. It is a public input of the proof, not built into the circuit: one setup serves every network.
#[derive(Clone)]
pub struct Ring { pub keys: Vec<Point>, pub need: u64 }
impl Ring {
    /// `need` = f+1. That the secrets of the keys are known (`proven`) must be checked separately.
    pub fn new(keys: Vec<Point>, need: usize) -> Option<Ring> {
        (need >= 1 && need <= keys.len() && keys.len() <= MAX && keys.iter().enumerate().all(|(i, k)| sound(k) && !keys[..i].contains(k))).then_some(Ring { keys, need: need as u64 })
    }
    /// The count, then `x, y, present?` for each place. An empty place is the identity point and does not count.
    pub fn public(&self) -> Vec<Fr> {
        std::iter::once(self.need.into()).chain((0..MAX).flat_map(|i| self.keys.get(i).map_or([Fr::zero(), Fr::one(), Fr::zero()], |k| [k.x, k.y, Fr::one()]))).collect()
    }
    /// Key sum of a valid set of exactly `need`
    fn sum(&self, who: u64) -> Option<Point> {
        if who.count_ones() as u64 != self.need || who.checked_shr(self.keys.len() as u32).unwrap_or(0) != 0 { return None; }
        Some((0..self.keys.len()).filter(|i| who >> i & 1 == 1).fold(Proj::zero(), |t, i| t + self.keys[i]).into_affine())
    }
    pub fn verify(&self, seal: &Seal, m: Fr) -> bool {
        let Some(a) = self.sum(seal.who) else { return false };
        challenge(&(base() * seal.s - a * seal.c).into_affine(), &a, m) == seal.c
    }
}

type P = (V, V);
fn double(cs: &ConstraintSystemRef<Fr>, (x, y): &P) -> Res<P> {
    let (xy, xx, yy) = (x * y, x.square()?, y.square()?);
    let (dx, dy) = (&xx + &yy, V::constant(2u64.into()) - &xx - &yy);
    Ok((over(cs, &(&xy + &xy), &dx)?, over(cs, &(&yy - &xx), &dy)?))
}
fn add(cs: &ConstraintSystemRef<Fr>, (x1, y1): &P, (x2, y2): &P) -> Res<P> {
    let (a, b) = (x1 * y2, y1 * x2);
    let u = (x1 + y1) * (y2 - x2) - &a + &b; // y1y2 - x1x2
    let t = &a * &b * Jub::COEFF_D;
    Ok((over(cs, &(&a + &b), &(V::one() + &t))?, over(cs, &u, &(V::one() - &t))?))
}
/// `n / d`; the denominator is never zero for points on the curve.
fn over(cs: &ConstraintSystemRef<Fr>, n: &V, d: &V) -> Res<V> {
    let q = V::new_witness(cs.clone(), || Ok(n.value()? * d.value()?.inverse().unwrap_or(Fr::ZERO)))?;
    q.mul_equals(d, n)?;
    Ok(q)
}
fn bits(cs: &ConstraintSystemRef<Fr>, v: &ark_ff::BigInt<4>, n: std::ops::Range<usize>) -> Res<Vec<V>> { n.map(|i| Ok(V::from(Boolean::new_witness(cs.clone(), || Ok(v.get_bit(i)))?))).collect() }
/// `s * B`: 3-bit windows, constant tables
fn fixed(cs: &ConstraintSystemRef<Fr>, b: &[V]) -> Res<P> {
    static T: OnceLock<Vec<[Point; 8]>> = OnceLock::new();
    let t = T.get_or_init(|| { let mut g = base(); (0..WINDOWS).map(|_| { let r = std::array::from_fn(|k| (g * Scalar::from(k as u64)).into_affine()); g *= Scalar::from(8u64); r }).collect() });
    let mut sum: P = (V::zero(), V::one());
    for (b, t) in b.chunks(3).zip(t) {
        let (ab, ac, bc) = (&b[0] * &b[1], &b[0] * &b[2], &b[1] * &b[2]);
        let abc = &ab * &b[2];
        let pick = |f: fn(&Point) -> Fr| {
            let v: Vec<Fr> = t.iter().map(f).collect();
            V::constant(v[0]) + &b[0] * (v[1] - v[0]) + &b[1] * (v[2] - v[0]) + &b[2] * (v[4] - v[0]) + &ab * (v[3] - v[2] - v[1] + v[0]) + &ac * (v[5] - v[4] - v[1] + v[0]) + &bc * (v[6] - v[4] - v[2] + v[0])
                + &abc * (v[7] - v[6] - v[5] - v[3] + v[4] + v[2] + v[1] - v[0])
        };
        sum = add(cs, &sum, &(pick(|p| p.x), pick(|p| p.y)))?;
    }
    Ok(sum)
}
/// `c * p`: 2-bit windows
fn scale(cs: &ConstraintSystemRef<Fr>, b: &[V], p: &P) -> Res<P> {
    let p2 = double(cs, p)?;
    let p3 = add(cs, &p2, p)?;
    let mut sum: Option<P> = None;
    for w in b.chunks(2).rev() {
        let ab = &w[0] * &w[1];
        let pick = |z: Fr, a: &V, b: &V, c: &V| V::constant(z) + &w[0] * (a - z) + &w[1] * (b - z) + &ab * (c - b - a + z);
        let q = (pick(Fr::zero(), &p.0, &p2.0, &p3.0), pick(Fr::one(), &p.1, &p2.1, &p3.1));
        sum = Some(match sum { None => q, Some(s) => { let s = double(cs, &double(cs, &s)?)?; add(cs, &s, &q)? } });
    }
    Ok(sum.unwrap())
}
/// The leaf was signed jointly by `need` relays of `ring`. Which ones stays hidden. Computes `R = sB - cA`; `c = H(R, A, m)` must hold.
pub fn sealed(cs: &ConstraintSystemRef<Fr>, ring: &[V], kind: u8, leaf: &V, seal: &Seal) -> Res<()> { sealed_if(cs, ring, kind, leaf, seal, &Boolean::TRUE) }
/// If `real` is false it shows nothing; the number of constraints does not change.
pub fn sealed_if(cs: &ConstraintSystemRef<Fr>, ring: &[V], kind: u8, leaf: &V, seal: &Seal, real: &Boolean<Fr>) -> Res<()> {
    let m = hv(cs, 25, &[V::constant((kind as u64).into()), leaf.clone()])?;
    let (mut a, mut count): (P, V) = ((V::zero(), V::one()), V::zero());
    for i in 0..MAX {
        let b = V::from(Boolean::new_witness(cs.clone(), || Ok(seal.who >> i & 1 == 1))?);
        let k = &ring[1 + 3 * i..4 + 3 * i];
        a = add(cs, &a, &(&b * &k[0], V::one() + &b * (&k[1] - V::one())))?;
        count += &b * &k[2];
    }
    count.conditional_enforce_equal(&ring[0], real)?;
    let c = bits(cs, &seal.c.into_bigint(), 0..CBITS)?;
    let minus = (V::zero() - &a.0, a.1.clone());
    let r = add(cs, &fixed(cs, &bits(cs, &seal.s.into_bigint(), 0..3 * WINDOWS)?)?, &scale(cs, &c, &minus)?)?;
    let e = hv(cs, 26, &[r.0, r.1, a.0, a.1, m])?;
    let sum = |b: &[V], from: usize| b.iter().enumerate().fold(V::zero(), |t, (i, b)| t + b * Fr::from(2u64).pow([(from + i) as u64]));
    let high = bits(cs, &e.value().unwrap_or_default().into_bigint(), CBITS..254)?;
    (sum(&c, 0) + sum(&high, CBITS)).conditional_enforce_equal(&e, real)
}
/// Empty signature: for setup and padding leaves
pub fn blank() -> Seal { Seal { who: 0, c: Scalar::zero(), s: Scalar::zero() } }

/// `Spend` without a list. Public: nf, zone, tag, value commitment, epoch; then the ring.
#[derive(Clone)]
pub struct SpendSealed { pub s: Spend, pub seal: Seal, pub ring: Ring }
/// `Pass` without a list
#[derive(Clone)]
pub struct PassSealed { pub s: Pass, pub seal: Seal, pub ring: Ring }
macro_rules! sealed_circuit { ($t:ty, $kind:expr) => {
    impl $t {
        /// Public inputs without the ring; the verifier adds the ring from its own network file.
        pub fn public(&self) -> Vec<Fr> { self.s.public()[1..].to_vec() }
    }
    impl ConstraintSynthesizer<Fr> for $t {
        fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Res<()> {
            let p: Vec<V> = std::iter::once(Ok(V::zero())).chain(self.public().into_iter().map(|v| inp(&cs, v))).collect::<Res<_>>()?;
            let ring: Vec<V> = self.ring.public().into_iter().map(|v| inp(&cs, v)).collect::<Res<_>>()?;
            let seal = self.seal;
            self.s.body(&cs, &p, |leaf| sealed(&cs, &ring, $kind, leaf, &seal))
        }
    }
} }
/// The kind in the message: a reservation and a paid note cannot replace each other.
pub const LOCKED: u8 = RESERVED;
pub const NOTE: u8 = CLOSED;
sealed_circuit!(SpendSealed, LOCKED);
sealed_circuit!(PassSealed, NOTE);

/// `Burn`, `Roll` and `Claim` without a list. `seals`: in the circuit's `member` order; `blank()` for padding.
#[derive(Clone)]
pub struct BurnSealed { pub s: zk::Burn, pub seals: Vec<Seal>, pub ring: Ring }
#[derive(Clone)]
pub struct RollSealed { pub s: zk::Roll, pub seals: Vec<Seal>, pub ring: Ring }
#[derive(Clone)]
pub struct ClaimSealed { pub s: zk::Claim, pub seals: Vec<Seal>, pub ring: Ring }
/// `skip`: places of the list-root commitments inside `public()`
macro_rules! sealed_step { ($t:ty, $skip:expr, $kind:expr) => {
    impl $t { pub fn public(&self) -> Vec<Fr> { self.s.public().into_iter().enumerate().filter(|(i, _)| !$skip.contains(i)).map(|x| x.1).collect() } }
    impl ConstraintSynthesizer<Fr> for $t {
        fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Res<()> {
            let mut p: Vec<V> = self.public().into_iter().map(|v| inp(&cs, v)).collect::<Res<_>>()?;
            for i in $skip { p.insert(i, V::zero()); }
            let ring: Vec<V> = self.ring.public().into_iter().map(|v| inp(&cs, v)).collect::<Res<_>>()?;
            let seals = self.seals;
            self.s.body(&cs, &p, |i, leaf, real| sealed_if(&cs, &ring, $kind(i), leaf, &seals[i], real))
        }
    }
} }
sealed_step!(BurnSealed, [0usize], |_| LOCKED);
sealed_step!(RollSealed, [5usize, 6], |i| if i == 0 { LOCKED } else { NOTE });
sealed_step!(ClaimSealed, [3usize], |_| NOTE);

pub fn points(v: &Nonce) -> String { frs(&[v[0].x, v[0].y, v[1].x, v[1].y]) }
pub fn unpoints(s: &str) -> Option<Nonce> {
    let v: Vec<Fr> = s.split(',').map(unfr).collect::<Option<_>>()?;
    let [a, b, c, d] = v[..] else { return None };
    Some([Point::new_unchecked(a, b), Point::new_unchecked(c, d)]).filter(|r| r.iter().all(sound))
}
pub fn hex_scalar(s: Scalar) -> String { hex(&s.into_bigint().to_bytes_le()) }
pub fn unhex_scalar(s: &str) -> Option<Scalar> { let v = Scalar::from_le_bytes_mod_order(&unhex(s)?); (hex_scalar(v) == s).then_some(v) }
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Shape { Spend, Pass, Burn, RollBatch, RollSlots, Claim }
/// The network's ring and ready verifiers for the circuits (built on first use)
pub struct Seals { pub ring: Ring, /** keep shared lists as well? */ pub lists: bool, checks: [OnceLock<Checker<'static>>; 6] }
impl Seals {
    /// Both paths together: signature and shared list
    pub fn new(ring: Ring) -> Self { Seals { ring, lists: true, checks: Default::default() } }
    /// Signature only. The relay neither keeps nor publishes lists; it does not store the certificate text, it only knows the leaf. Spreading the certificate is up to its holder.
    pub fn only(ring: Ring) -> Self { Seals { lists: false, ..Seals::new(ring) } }
    pub fn verify(&self, k: Shape, public: &[Fr], proof: &[u8]) -> bool { self.checker(k).verify(public, proof) }
    fn checker(&self, k: Shape) -> &Checker<'static> {
        let key = [k_spend_sealed, k_pass_sealed, k_burn_sealed, k_roll_batch_sealed, k_roll_slots_sealed, k_claim_sealed][k as usize];
        self.checks[k as usize].get_or_init(|| Checker::new(key(), &self.ring))
    }
    /// To be verified in a batch
    pub fn check(&self, k: Shape, public: &[Fr], proof: &[u8]) -> Option<crate::batch::Check> { let c = self.checker(k); crate::batch::Check::new(c.k, c.fixed, c.own, public, proof) }
}
/// Ring inputs are constant across the network: their shares are added once, leaving no extra verification work per proof.
pub struct Checker<'a> { k: &'a zk::Keys, fixed: G1Projective, own: usize }
impl<'a> Checker<'a> {
    pub fn new(k: &'a zk::Keys, ring: &Ring) -> Self {
        let (g, r) = (&k.vk.vk.gamma_abc_g1, ring.public());
        let own = g.len() - 1 - r.len();
        Checker { k, own, fixed: r.iter().zip(&g[1 + own..]).fold(g[0].into_group(), |t, (x, g)| t + *g * x) }
    }
    pub fn verify(&self, public: &[Fr], proof: &[u8]) -> bool {
        if public.len() != self.own || proof.len() != zk::PROOF { return false; }
        let Ok(p) = ark_groth16::Proof::<Bn254>::deserialize_compressed(proof) else { return false };
        let g = public.iter().zip(&self.k.vk.vk.gamma_abc_g1[1..]).fold(self.fixed, |t, (x, g)| t + *g * x);
        Groth16::<Bn254>::verify_proof_with_prepared_inputs(&self.k.vk, &p, &g).unwrap_or(false)
    }
}
fn some_ring() -> Ring { Ring { keys: vec![], need: 0 } }
pub fn k_spend_sealed() -> &'static zk::Keys {
    static K: OnceLock<zk::Keys> = OnceLock::new();
    let z = Fr::zero();
    K.get_or_init(|| zk::setup(SpendSealed { s: Spend { sk: z, rid: z, i: 0, tag: z, root: z, path: zk::Path::empty(), zone: 0, w: 1, now: 0, rs: z }, seal: blank(), ring: some_ring() }, 12))
}
pub fn k_pass_sealed() -> &'static zk::Keys {
    static K: OnceLock<zk::Keys> = OnceLock::new();
    let z = Fr::zero();
    K.get_or_init(|| zk::setup(PassSealed { s: Pass { sk: z, note: zk::Note { nf: z, rho: zk::zoned(z, 0), a: 0, t: z, path: None }, base: z, zone: 0, tag: z, root: z, path: zk::Path::empty(), cs: z }, seal: blank(), ring: some_ring() }, 13))
}
pub fn k_burn_sealed() -> &'static zk::Keys {
    static K: OnceLock<zk::Keys> = OnceLock::new();
    let z = Fr::zero();
    K.get_or_init(|| zk::setup(BurnSealed { s: zk::Burn { sk: z, rid: z, zone: 0, root: z, path: zk::Path::empty(), real: [true; zk::SLOTS], w: 1, now: 0, rs: z }, seals: vec![blank()], ring: some_ring() }, 14))
}
pub fn k_roll_batch_sealed() -> &'static zk::Keys {
    static K: OnceLock<zk::Keys> = OnceLock::new();
    K.get_or_init(|| zk::setup(RollSealed { s: zk::empty_roll(zk::Fin::Batch([false; zk::SLOTS], zk::Path::empty())), seals: vec![blank(); 2], ring: some_ring() }, 15))
}
pub fn k_roll_slots_sealed() -> &'static zk::Keys {
    static K: OnceLock<zk::Keys> = OnceLock::new();
    K.get_or_init(|| zk::setup(RollSealed { s: zk::empty_roll(zk::Fin::Slots(vec![None; zk::SLOTS])), seals: vec![blank(); 1 + zk::SLOTS], ring: some_ring() }, 16))
}
pub fn k_claim_sealed() -> &'static zk::Keys {
    static K: OnceLock<zk::Keys> = OnceLock::new();
    let z = Fr::zero();
    let pay = vec![zk::Note { nf: z, rho: z, a: 0, t: z, path: None }; zk::CLAIMS];
    K.get_or_init(|| zk::setup(ClaimSealed { s: zk::Claim { sk: z, b: 0, r0: z, r1: z, open: false, fee: 0, root: z, cs: z, pay }, seals: vec![blank(); zk::CLAIMS], ring: some_ring() }, 17))
}
