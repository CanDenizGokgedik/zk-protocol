//! Sealed vote: the line `tally choice 3` encrypts the choice under the relays' joint key. A single vote is never opened, only the totals per option.
//!
//! Encryption is exponential ElGamal (Baby Jubjub; cheap inside a circuit): `R = rG`, `C_i = rH_i + b_iG`; `b` is 1 at the chosen place and 0 elsewhere, and
//! the circuit proves that. Every option has its own key, so sharing the same `r` is safe.
//! The relays generate the keys together (Feldman sharing); opening takes `t = n-f` relays. If an honest relay opens a single sum per job,
//! two different sets cannot be opened: both need `n-f` shares and meet in an honest relay. Otherwise the difference of two sums would reveal a single vote.
//! The methods are known (Pedersen 1991, Cramer-Gennaro-Schoenmakers 1997); this implementation has not been audited.
use crate::{web::{hash, Seal}, wire::{hex, unhex}, zk::{h, hv, wit, Res, V}};
use ark_bn254::Fr;
use ark_ec::{twisted_edwards::{Affine, MontCurveConfig, Projective, TECurveConfig}, AffineRepr, CurveConfig, CurveGroup};
use ark_ff::{BigInteger, Field, Fp256, MontBackend, MontFp, One, PrimeField, UniformRand, Zero};
use ark_r1cs_std::{alloc::AllocVar, convert::ToBitsGadget, boolean::Boolean, eq::EqGadget, fields::FieldVar, R1CSVar};
use ark_relations::r1cs::ConstraintSystemRef;
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use rand::rngs::OsRng;
use sha2::{Digest, Sha256};
use x25519_dalek::{PublicKey, StaticSecret};
type R<T> = Result<T, String>;

#[allow(unexpected_cfgs)]
mod scalar {
    use ark_ff::MontConfig;
    #[derive(MontConfig)]
    #[modulus = "2736030358979909402780800718157159386076813972158567259200215660948447373041"]
    #[generator = "31"]
    pub struct ScalarConfig;
}
pub use scalar::ScalarConfig;
pub type Sc = Fp256<MontBackend<ScalarConfig, 4>>;
#[derive(Clone, Default, PartialEq, Eq)]
pub struct Jub;
impl CurveConfig for Jub {
    type BaseField = Fr;
    type ScalarField = Sc;
    const COFACTOR: &'static [u64] = &[8];
    const COFACTOR_INV: Sc = MontFp!("2394026564107420727433200628387514462817212225638746351800188703329891451411");
}
const D: Fr = MontFp!("9706598848417545097372247223557719406784115219466060233080913168975159366771");
impl TECurveConfig for Jub {
    const COEFF_A: Fr = Fr::ONE;
    const COEFF_D: Fr = D;
    const GENERATOR: Pt = Pt::new_unchecked(MontFp!("19698561148652590122159747500897617769866003486955115824547446575314762165298"), MontFp!("19298250018296453272277890825869354524455968081175474282777126169995084727839"));
    type MontCurveConfig = Jub;
}
impl MontCurveConfig for Jub {
    // only required by the trait; not used in computation. A = 2(a+d)/(a-d), B = 4/(a-d)
    const COEFF_A: Fr = MontFp!("168698");
    const COEFF_B: Fr = MontFp!("168700");
    type TECurveConfig = Jub;
}
pub type Pt = Affine<Jub>;
pub type Pj = Projective<Jub>;

/// Most options
pub const MAX: usize = 8;
const BITS: usize = 251;
fn g() -> Pt { Pt::generator() }
fn bytes<T: CanonicalSerialize>(x: &T) -> Vec<u8> { let mut b = vec![]; x.serialize_compressed(&mut b).unwrap(); b }
fn read<T: CanonicalDeserialize>(b: &[u8], n: usize) -> Option<T> { if b.len() != n { return None; } T::deserialize_compressed(b).ok() }
fn fields(p: &[Pt]) -> Vec<Fr> { p.iter().flat_map(|p| [p.x, p.y]).collect() }
/// Point from field elements; curve and subgroup are checked.
fn point(x: Fr, y: Fr) -> Option<Pt> { let p = Pt::new_unchecked(x, y); (p.is_on_curve() && p.is_in_correct_subgroup_assuming_on_curve()).then_some(p) }

/// Hash of the keys, a public input of the circuit. The circuit does not check that points are on the curve: the hash is computed from checked keys.
pub fn key_id(keys: &[Pt]) -> Fr { h(1200 + keys.len() as u64, &fields(keys)) }
/// Number of public values of a program's `tally` line: key hash, R, C_1..C_k
pub fn width(k: usize) -> usize { 3 + 2 * k }

// Circuit: a = 1 and d is not a square, so the addition formula holds for all points of the curve.
type Pv = (V, V);
fn add(cs: &ConstraintSystemRef<Fr>, p: &Pv, q: &Pv) -> Res<Pv> {
    let (a, b) = (&p.0 * &q.0, &p.1 * &q.1);
    let e = (&p.0 + &p.1) * (&q.0 + &q.1) - &a - &b; // x1y2 + y1x2
    let k = &a * &b * D;
    let div = |n: &V, d: &V| -> Res<V> { let z = wit(cs, n.value().and_then(|n| Ok(n * d.value()?.inverse().unwrap_or_default())).unwrap_or_default())?; z.mul_equals(d, n)?; Ok(z) };
    Ok((div(&e, &(&k + Fr::one()))?, div(&(&b - &a), &(V::one() - &k))?))
}
fn mul(cs: &ConstraintSystemRef<Fr>, bits: &[Boolean<Fr>], p: &Pv, start: Pv) -> Res<Pv> {
    let (mut acc, mut p) = (start, p.clone());
    for (i, b) in bits.iter().enumerate() {
        let b = V::from(b.clone());
        acc = add(cs, &acc, &(&b * &p.0, &b * (&p.1 - Fr::one()) + Fr::one()))?;
        if i + 1 < bits.len() { p = add(cs, &p, &p)?; }
    }
    Ok(acc)
}
/// `choice` must be 1..=k; otherwise the circuit is not satisfied. Returns `width(k)` public values.
pub fn seal_var(cs: &ConstraintSystemRef<Fr>, choice: &V, keys: &[Pt], r: Sc) -> Res<Vec<V>> {
    let k = keys.len();
    let hs: Vec<Pv> = keys.iter().map(|p| Ok((wit(cs, p.x)?, wit(cs, p.y)?))).collect::<Res<_>>()?;
    let mut out = vec![hv(cs, 1200 + k as u64, &hs.iter().flat_map(|p| [p.0.clone(), p.1.clone()]).collect::<Vec<_>>())?];
    let (mut one, mut sum, mut b) = (V::zero(), V::zero(), vec![]);
    for i in 1..=k as u64 {
        let x = V::from(Boolean::new_witness(cs.clone(), || Ok(choice.value()? == Fr::from(i)))?);
        one += &x;
        sum += &x * Fr::from(i);
        b.push(x);
    }
    one.enforce_equal(&V::one())?;
    sum.enforce_equal(choice)?;
    let r = r.into_bigint();
    let bits: Vec<_> = (0..BITS).map(|i| Boolean::new_witness(cs.clone(), || Ok(r.get_bit(i)))).collect::<Res<_>>()?;
    let gen = (V::constant(g().x), V::constant(g().y));
    let zero = (V::zero(), V::one());
    let mut put = |p: Pv| { out.push(p.0); out.push(p.1); };
    put(mul(cs, &bits, &gen, zero)?);
    for (h, b) in hs.iter().zip(&b) { put(mul(cs, &bits, h, (b * g().x, b * (g().y - Fr::one()) + Fr::one()))?); }
    Ok(out)
}

// ---- note key: the point `take` shows is `sG`; only someone who knows `s` can have it marked (Schnorr)
fn scalar(s: Fr) -> Sc { Sc::from_le_bytes_mod_order(&s.into_bigint().to_bytes_le()) }
pub fn spend_point(s: Fr) -> Pt { (g() * scalar(s)).into_affine() }
/// The bits of `s` have a single decomposition (`to_bits_le` checks it is below the field): no second point, and so no second spend, can be made with `s + p`.
pub fn spend_var(cs: &ConstraintSystemRef<Fr>, s: &V) -> Res<(V, V)> {
    let (mut acc, mut p) = ((V::zero(), V::one()), Pj::from(g()));
    for b in s.to_bits_le()? {
        let (a, b) = (p.into_affine(), V::from(b));
        acc = add(cs, &acc, &(&b * a.x, &b * (a.y - Fr::one()) + Fr::one()))?;
        p += p;
    }
    Ok(acc)
}
/// Note key from public values; points off the curve, outside the subgroup and the identity are refused.
pub fn spend_read(x: Fr, y: Fr) -> Option<Pt> { point(x, y).filter(|p| !p.is_zero()) }
pub fn own(s: Fr, ctx: &str) -> Vec<u8> {
    let (w, p) = (random(), spend_point(s));
    let r = (g() * w).into_affine();
    [bytes(&r), bytes(&(w + own_ask(ctx, &p, &r) * scalar(s)))].concat()
}
fn own_ask(ctx: &str, p: &Pt, r: &Pt) -> Sc { challenge(&[b"zkp-own-v1", ctx.as_bytes(), &bytes(p), &bytes(r)]) }
pub fn owned(p: &Pt, ctx: &str, sig: &[u8]) -> bool { read::<(Pt, Sc)>(sig, 64).is_some_and(|(r, z)| g() * z == *p * own_ask(ctx, p, &r) + r) }

/// A sealed vote or a sum of votes
#[derive(Clone, Debug, PartialEq)]
pub struct Sealed { pub r: Pt, pub c: Vec<Pt> }
impl Sealed {
    pub fn new(keys: &[Pt], choice: usize, r: Sc) -> Sealed { Sealed { r: (g() * r).into_affine(), c: keys.iter().enumerate().map(|(i, h)| (*h * r + if i + 1 == choice { g() } else { Pt::zero() }).into_affine()).collect() } }
    /// From public values; `None` if the key hash is not the expected one or a point is damaged.
    pub fn read(keys: &[Pt], v: &[Fr]) -> Option<Sealed> {
        if v.len() != width(keys.len()) || v[0] != key_id(keys) { return None; }
        let p = v[1..].chunks(2).map(|p| point(p[0], p[1])).collect::<Option<Vec<_>>>()?;
        Some(Sealed { r: p[0], c: p[1..].to_vec() })
    }
    pub fn public(&self, keys: &[Pt]) -> Vec<Fr> { [vec![key_id(keys)], fields(&[self.r]), fields(&self.c)].concat() }
    pub fn sum(k: usize, v: &[Sealed]) -> Sealed {
        let add = |f: &dyn Fn(&Sealed) -> Pt| v.iter().map(|s| Pj::from(f(s))).sum::<Pj>().into_affine();
        Sealed { r: add(&|s| s.r), c: (0..k).map(|i| add(&|s| s.c[i])).collect() }
    }
}
pub fn random() -> Sc { Sc::rand(&mut OsRng) }
/// Randomness derived from the secrets: resubmitting the same vote sends the same seal; otherwise a second attempt would count as "another answer".
pub fn derive(parts: &[&[u8]]) -> Sc {
    let half = |k: &[u8]| hash(&[&[b"zkp-seal-r-v1", k], parts].concat());
    Sc::from_le_bytes_mod_order(&[half(b"0"), half(b"1")].concat())
}

/// A proof of the seal independent of the setup: each C_i holds 0 or 1, they sum to 1, and the maker knows `r` (Cramer-Damgård-Schoenmakers).
/// A relay gives its opening share based on this. The Groth16 proof would not be enough: whoever made the key could have someone else's seal opened through
/// a fake job with a copied seal. `ctx` is the entire result holding the seal; the proof cannot be moved to another job or mark.
pub fn attest(ctx: &str, keys: &[Pt], s: &Sealed, r: Sc) -> Vec<u8> {
    let mut com = vec![];
    let w: Vec<_> = keys.iter().zip(&s.c).map(|(h, c)| {
        let (one, w, e, z) = (Pj::from(*c) != *h * r, random(), random(), random()); // e, z: the simulation of the other branch
        let real = [(g() * w).into_affine(), (*h * w).into_affine()];
        let d = Pj::from(*c) - if one { Pt::zero() } else { g() };
        let fake = [(g() * z - s.r * e).into_affine(), (*h * z - d.into_affine() * e).into_affine()];
        com.extend(if one { [fake, real] } else { [real, fake] }.concat());
        (one, w, e, z)
    }).collect();
    let v = random();
    com.extend([(g() * v).into_affine(), (total(keys) * v).into_affine()]);
    let e = seal_ask(ctx, keys, s, &com);
    let mut out = vec![e];
    for (one, w, f, z) in w { let real = w + (e - f) * r; out.extend(if one { [f, z, real] } else { [e - f, real, z] }); }
    out.push(v + e * r);
    out.iter().flat_map(bytes).collect()
}
fn total(p: &[Pt]) -> Pt { p.iter().map(|p| Pj::from(*p)).sum::<Pj>().into_affine() }
fn seal_ask(ctx: &str, keys: &[Pt], s: &Sealed, com: &[Pt]) -> Sc { let all: Vec<u8> = keys.iter().chain([&s.r]).chain(&s.c).chain(com).flat_map(bytes).collect(); challenge(&[b"zkp-seal-v1", ctx.as_bytes(), &all]) }
/// `s` must have passed `Sealed::read` (points in the subgroup).
pub fn attested(ctx: &str, keys: &[Pt], s: &Sealed, p: &[u8]) -> bool {
    let k = keys.len();
    if s.c.len() != k || p.len() != 32 * (3 * k + 2) { return false; }
    let Some(x) = p.chunks(32).map(|b| read::<Sc>(b, 32)).collect::<Option<Vec<_>>>() else { return false };
    let e = x[0];
    let mut com = vec![];
    for i in 0..k {
        let (e0, z0, z1) = (x[1 + 3 * i], x[2 + 3 * i], x[3 + 3 * i]);
        for (b, e, z) in [(false, e0, z0), (true, e - e0, z1)] {
            let d = (Pj::from(s.c[i]) - if b { g() } else { Pt::zero() }).into_affine();
            com.extend([(g() * z - s.r * e).into_affine(), (keys[i] * z - d * e).into_affine()]);
        }
    }
    let (z, d) = (x[3 * k + 1], (Pj::from(total(&s.c)) - g()).into_affine());
    com.extend([(g() * z - s.r * e).into_affine(), (total(keys) * z - d * e).into_affine()]);
    seal_ask(ctx, keys, s, &com) == e
}

// ---- joint key ----
fn challenge(parts: &[&[u8]]) -> Sc { Sc::from_le_bytes_mod_order(&hash(parts)) }
/// A relay's deal: for each option, the commitment to a secret polynomial of degree `t-1` and its values encrypted to the other relays.
#[derive(Clone)]
pub struct Deal { pub from: usize, commits: Vec<Vec<Pt>>, pop: Vec<(Pt, Sc)>, shares: Vec<Vec<u8>>, sig: Vec<u8> }
fn eval(c: &[Pt], j: usize) -> Pj { let x = Sc::from(j as u64 + 1); c.iter().rev().fold(Pj::zero(), |a, c| a * x + c) }
fn mask(net: &str, from: usize, to: usize, s: &[u8; 32], e: &[u8; 32]) -> Seal { Seal::new(s, &hash(&[b"zkp-deal-v1", net.as_bytes(), &[from as u8, to as u8], e]), "deal") }
impl Deal {
    /// `keys`: the relays' signing keys; shares are encrypted with X25519 keys derived from them.
    pub fn new(net: &str, keys: &[VerifyingKey], t: usize, from: usize, key: &SigningKey) -> Deal {
        let polys: Vec<Vec<Sc>> = (0..MAX).map(|_| (0..t).map(|_| random()).collect()).collect();
        let commits: Vec<Vec<Pt>> = polys.iter().map(|p| p.iter().map(|a| (g() * a).into_affine()).collect()).collect();
        // proof of knowing the constant term: nobody can steer the key with a made-up commitment after seeing the others'
        let pop = polys.iter().zip(&commits).enumerate().map(|(i, (p, c))| { let k = random(); let r = (g() * k).into_affine(); (r, k + Self::ask(net, from, i, &c[0], &r) * p[0]) }).collect();
        let shares = keys.iter().enumerate().map(|(j, k)| {
            let x = Sc::from(j as u64 + 1);
            let m: Vec<u8> = polys.iter().flat_map(|p| bytes(&p.iter().rev().fold(Sc::zero(), |a, c| a * x + c))).collect();
            let e = StaticSecret::random_from_rng(OsRng);
            let pe = PublicKey::from(&e);
            let s = e.diffie_hellman(&PublicKey::from(k.to_montgomery().to_bytes()));
            [pe.as_bytes().to_vec(), mask(net, from, j, s.as_bytes(), pe.as_bytes()).put(&m, b"")].concat()
        }).collect();
        let mut d = Deal { from, commits, pop, shares, sig: vec![] };
        d.sig = key.sign(d.stmt(net).as_bytes()).to_bytes().to_vec();
        d
    }
    fn ask(net: &str, from: usize, i: usize, a: &Pt, r: &Pt) -> Sc { challenge(&[b"zkp-deal-v1|POP", net.as_bytes(), &[from as u8, i as u8], &bytes(a), &bytes(r)]) }
    fn body(&self) -> String {
        let list = |v: Vec<Vec<u8>>| v.iter().map(|b| hex(b)).collect::<Vec<_>>().join(",");
        format!("{} {} {} {}", self.from, list(self.commits.iter().map(|c| c.iter().flat_map(bytes).collect()).collect()), list(self.pop.iter().map(bytes).collect()), list(self.shares.clone()))
    }
    fn stmt(&self, net: &str) -> String { format!("zkp-deal-v1|{net}|{}", self.body()) }
    pub fn text(&self) -> String { format!("zkp-deal-v1 {} {}\n", self.body(), hex(&self.sig)) }
    pub fn parse(s: &str, t: usize, n: usize) -> Option<Deal> {
        let [tag, from, c, p, sh, sig] = s.trim_end().split(' ').collect::<Vec<_>>()[..] else { return None };
        let list = |s: &str| s.split(',').map(unhex).collect::<Option<Vec<_>>>();
        let commits = list(c)?.iter().map(|b| if b.len() == 32 * t { b.chunks(32).map(|c| read(c, 32)).collect::<Option<Vec<Pt>>>() } else { None }).collect::<Option<Vec<_>>>()?;
        let pop = list(p)?.iter().map(|b| read(b, 64)).collect::<Option<Vec<_>>>()?;
        let d = Deal { from: from.parse().ok()?, commits, pop, shares: list(sh)?, sig: unhex(sig)? };
        (tag == "zkp-deal-v1" && d.from < n && d.commits.len() == MAX && d.pop.len() == MAX && d.shares.len() == n && d.shares.iter().all(|s| s.len() == 32 + 32 * MAX + 16)).then_some(d)
    }
    /// The part everyone can check
    fn ok(&self, net: &str, key: &VerifyingKey) -> bool {
        let sig = <[u8; 64]>::try_from(&self.sig[..]).map(|b| Signature::from_bytes(&b));
        sig.is_ok_and(|s| key.verify_strict(self.stmt(net).as_bytes(), &s).is_ok())
            && self.commits.iter().zip(&self.pop).enumerate().all(|(i, (c, (r, z)))| !c[0].is_zero() && g() * z == c[0] * Self::ask(net, self.from, i, &c[0], r) + r)
    }
}
/// The relays' joint public key. Made of every relay's deal; anyone computes the same from the same deals.
#[derive(Clone, Debug, PartialEq)]
pub struct Group { pub t: usize, pub n: usize, a: Vec<Vec<Pt>> }
/// A relay's opening share; secret.
pub struct Secret { pub i: usize, x: Vec<Sc> }
impl Group {
    pub fn new(net: &str, keys: &[VerifyingKey], t: usize, deals: &[Deal]) -> R<Group> {
        if deals.len() != keys.len() || (0..keys.len()).any(|i| deals[i].from != i) { return Err("the deal of every relay is needed, in order".into()); }
        for d in deals { if d.commits.iter().any(|c| c.len() != t) || !d.ok(net, &keys[d.from]) { return Err(format!("the deal of relay {} is damaged", d.from)); } }
        let a: Vec<Vec<Pt>> = (0..MAX).map(|i| (0..t).map(|m| deals.iter().map(|d| Pj::from(d.commits[i][m])).sum::<Pj>().into_affine()).collect()).collect();
        if a.iter().any(|a| a[0].is_zero()) { return Err("damaged joint key".into()); }
        Ok(Group { t, n: keys.len(), a })
    }
    /// Keys of the first `k` options
    pub fn keys(&self, k: usize) -> Vec<Pt> { self.a[..k].iter().map(|a| a[0]).collect() }
    /// The file of all deals: one relay per line, in order.
    pub fn read(net: &str, keys: &[VerifyingKey], t: usize, file: &str) -> R<(Group, Vec<Deal>)> {
        let d = file.lines().enumerate().map(|(i, l)| Deal::parse(l, t, keys.len()).ok_or(format!("deal {} is damaged", i + 1))).collect::<R<Vec<_>>>()?;
        Ok((Group::new(net, keys, t, &d)?, d))
    }
    pub fn text(&self) -> String { format!("{} {}", self.t, self.a.iter().map(|a| hex(&a.iter().flat_map(bytes).collect::<Vec<_>>())).collect::<Vec<_>>().join(",")) }
    pub fn parse(s: &str, n: usize) -> Option<Group> {
        let (t, a) = s.split_once(' ')?;
        let t: usize = t.parse().ok()?;
        if t == 0 || t > n { return None; }
        let a = a.split(',').map(|x| { let b = unhex(x)?; if b.len() != 32 * t { return None; } b.chunks(32).map(|c| read(c, 32)).collect::<Option<Vec<Pt>>>() }).collect::<Option<Vec<_>>>()?;
        (a.len() == MAX && a.iter().all(|a| !a[0].is_zero())).then_some(Group { t, n, a })
    }
}
impl Secret {
    /// Opens the shares sent to it and checks them against the commitments; if one fails the setup must stop, and that relay is known.
    pub fn new(net: &str, i: usize, key: &SigningKey, deals: &[Deal]) -> R<Secret> {
        let me = StaticSecret::from(key.to_scalar_bytes());
        let mut x = vec![Sc::zero(); MAX];
        for d in deals {
            let bad = || format!("relay {} sent you a wrong share: repeat the setup without it", d.from);
            let (e, c) = d.shares[i].split_at(32);
            let e: [u8; 32] = e.try_into().unwrap();
            let m = mask(net, d.from, i, me.diffie_hellman(&PublicKey::from(e)).as_bytes(), &e).get(c, b"").map_err(|_| bad())?;
            for (k, s) in m.chunks(32).enumerate() {
                let s: Sc = read(s, 32).ok_or_else(bad)?;
                if g() * s != eval(&d.commits[k], i) { return Err(bad()); }
                x[k] += s;
            }
        }
        Ok(Secret { i, x })
    }
    pub fn text(&self) -> String { hex(&bytes(&self.x)) }
    pub fn parse(s: &str, i: usize, g0: &Group) -> Option<Secret> {
        let b = unhex(s.trim())?;
        if b.len() != 8 + 32 * MAX || b[..8] != (MAX as u64).to_le_bytes() { return None; }
        let x: Vec<Sc> = CanonicalDeserialize::deserialize_compressed(&b[..]).ok()?;
        x.iter().zip(&g0.a).all(|(x, a)| g() * x == eval(a, i)).then_some(Secret { i, x })
    }
    /// Share for opening the sum. **The caller must give a share for only one sum per job.** `ctx`: job and vote set.
    pub fn open(&self, ctx: &str, s: &Sealed) -> Part {
        let d: Vec<Pt> = self.x[..s.c.len()].iter().map(|x| (s.r * x).into_affine()).collect();
        let z = self.x.iter().zip(&d).enumerate().map(|(k, (x, d))| {
            let w = random();
            let (a, b) = ((g() * w).into_affine(), (s.r * w).into_affine());
            (a, b, w + Part::ask(ctx, self.i, k, &(g() * x).into_affine(), &s.r, d, &a, &b) * x)
        }).collect();
        Part { i: self.i, d, z }
    }
}
/// A relay's share for opening the sum, and a proof that it was computed with the right key (Chaum-Pedersen)
#[derive(Clone, Debug, PartialEq)]
pub struct Part { pub i: usize, d: Vec<Pt>, z: Vec<(Pt, Pt, Sc)> }
impl Part {
    #[allow(clippy::too_many_arguments)]
    fn ask(ctx: &str, i: usize, k: usize, v: &Pt, r: &Pt, d: &Pt, a: &Pt, b: &Pt) -> Sc { challenge(&[b"zkp-open-v1", ctx.as_bytes(), &[i as u8, k as u8], &bytes(v), &bytes(r), &bytes(d), &bytes(a), &bytes(b)]) }
    pub fn ok(&self, ctx: &str, gr: &Group, s: &Sealed) -> bool {
        self.i < gr.n && self.d.len() == s.c.len() && self.z.len() == s.c.len() && self.d.iter().zip(&self.z).enumerate().all(|(k, (d, (a, b, z)))| {
            let v = eval(&gr.a[k], self.i).into_affine();
            let e = Self::ask(ctx, self.i, k, &v, &s.r, d, a, b);
            g() * z == v * e + a && s.r * z == *d * e + b
        })
    }
    pub fn text(&self) -> String { format!("{};{};{}", self.i, hex(&self.d.iter().flat_map(bytes).collect::<Vec<_>>()), hex(&self.z.iter().flat_map(bytes).collect::<Vec<_>>())) }
    pub fn parse(s: &str) -> Option<Part> {
        let [i, d, z] = s.split(';').collect::<Vec<_>>()[..] else { return None };
        let (d, z) = (unhex(d)?, unhex(z)?);
        if d.is_empty() || d.len() > 32 * MAX || d.len() % 32 != 0 || z.len() != 3 * d.len() { return None; }
        Some(Part { i: i.parse().ok()?, d: d.chunks(32).map(|c| read(c, 32)).collect::<Option<_>>()?, z: z.chunks(96).map(|c| read(c, 96)).collect::<Option<_>>()? })
    }
}
/// Opens the sum with `t` correct shares; wrong ones are dropped. `votes`: number of votes in the set. Returns votes per option.
pub fn tally(gr: &Group, ctx: &str, s: &Sealed, parts: &[Part], votes: usize) -> R<Vec<usize>> {
    let mut good: Vec<&Part> = vec![];
    for p in parts { if good.len() < gr.t && !good.iter().any(|q| q.i == p.i) && p.ok(ctx, gr, s) { good.push(p); } }
    if good.len() < gr.t { return Err(format!("{} correct shares are needed to open, there are {}", gr.t, good.len())); }
    let x = |p: &Part| Sc::from(p.i as u64 + 1);
    let l: Vec<Sc> = good.iter().map(|p| good.iter().filter(|q| q.i != p.i).map(|q| x(q) * (x(q) - x(p)).inverse().unwrap()).product()).collect();
    let out: Vec<usize> = s.c.iter().enumerate().map(|(k, c)| {
        let m = Pj::from(*c) - good.iter().zip(&l).map(|(p, l)| p.d[k] * l).sum::<Pj>();
        let mut at = Pj::zero();
        (0..=votes).find(|_| { let hit = at == m; at += g(); hit }).ok_or("the sum could not be decoded: the set contains a bad vote".to_string())
    }).collect::<R<_>>()?;
    if out.iter().sum::<usize>() != votes { return Err("the options do not add up to the number of votes: the set contains a bad vote".into()); }
    Ok(out)
}
/// Name of a vote set; independent of order.
pub fn set_id(stmts: &[String]) -> String { let mut v: Vec<[u8; 32]> = stmts.iter().map(|s| Sha256::digest(s).into()).collect(); v.sort(); hex(&hash(&v.iter().map(|x| &x[..]).collect::<Vec<_>>())) }
