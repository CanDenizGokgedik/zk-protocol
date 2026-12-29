//! Several people build a Groth16 key together. If at least one of them forgot their share, nobody can forge proofs.
//!
//! A small, per-circuit version of the known two-phase method (Bowe, Gabizon, Miers 2017), without a random beacon. Not audited.
//!   Phase 1: powers of tau, alpha, beta. Every participant multiplies all three by their own secret numbers.
//!   switch:   the circuit's key is computed from these points without knowing any secret (delta = 1).
//!   Phase 2: every participant multiplies delta and divides the h and l queries.
//! Each contribution carries a Schnorr proof relative to the previous point and is bound to the whole transcript so far. Intermediate states are not stored:
//! the final points are checked against the last contributions in the transcript with pairings.
use crate::{lang::{self, Circuit, Lang}, wire::{hex, unhex}};
use ark_bn254::{Bn254, Fr, G1Affine, G1Projective as G1, G2Affine, G2Projective as G2};
use ark_ec::{pairing::Pairing, AffineRepr, CurveGroup, VariableBaseMSM};
use ark_ff::{Field, One, PrimeField, UniformRand, Zero};
use ark_groth16::{ProvingKey, VerifyingKey};
use ark_poly::{EvaluationDomain, Radix2EvaluationDomain};
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystem, OptimizationGoal, SynthesisMode};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use rand::rngs::OsRng;
use sha2::{Digest, Sha256};
use std::path::Path;
type R<T> = Result<T, String>;

/// Splits work among cores; order is kept.
fn par<T: Sync, U: Send>(v: &[T], f: impl Fn(usize, &T) -> U + Sync) -> Vec<U> {
    let k = (v.len() / std::thread::available_parallelism().map_or(1, |n| n.get().min(16)) + 1).max(16);
    std::thread::scope(|s| { let f = &f; let t: Vec<_> = v.chunks(k).enumerate().map(|(c, x)| s.spawn(move || x.iter().enumerate().map(|(i, y)| f(c * k + i, y)).collect::<Vec<_>>())).collect(); t.into_iter().flat_map(|t| t.join().unwrap()).collect() })
}
fn powers(x: Fr, n: usize) -> Vec<Fr> { let mut c = Fr::one(); (0..n).map(|_| { let y = c; c *= x; y }).collect() }
fn dice(n: usize) -> Vec<Fr> { (0..n).map(|_| Fr::from(rand::random::<u128>())).collect() }
fn bytes<T: CanonicalSerialize>(x: &T) -> Vec<u8> { let mut b = vec![]; x.serialize_compressed(&mut b).unwrap(); b }
fn msm(p: &[G1Affine], r: &[Fr]) -> G1Affine { G1::msm_unchecked(p, r).into_affine() }
fn same(a: G1Affine, b: G2Affine, c: G1Affine, d: G2Affine) -> bool { Bn254::pairing(a, b) == Bn254::pairing(c, d) }
/// v[i+1] = tau * v[i], all at once: a single pairing with random coefficients.
fn chain(v: &[G1Affine], tau: G2Affine) -> bool { let r = dice(v.len() - 1); same(msm(&v[1..], &r), G2Affine::generator(), msm(&v[..v.len() - 1], &r), tau) }

/// A participant's contribution: the new points and a Schnorr proof (R, z) for each.
#[derive(Clone, Debug, PartialEq)]
pub struct Share { pub name: String, new: Vec<G1Affine>, pf: Vec<(G1Affine, Fr)> }
fn challenge(at: &[u8; 32], name: &str, i: usize, old: G1Affine, new: &[G1Affine], r: G1Affine) -> Fr {
    let mut h = Sha256::new();
    for p in [&b"zkp-setup-v1|POK"[..], at, &(name.len() as u64).to_be_bytes(), name.as_bytes(), &[i as u8], &bytes(&old), &bytes(&new.to_vec()), &bytes(&r)] { h.update(p); }
    Fr::from_be_bytes_mod_order(&h.finalize())
}
impl Share {
    fn new(at: &[u8; 32], name: &str, old: &[G1Affine], x: &[Fr]) -> Share {
        let new: Vec<_> = old.iter().zip(x).map(|(o, x)| (*o * x).into_affine()).collect();
        let pf = (0..old.len()).map(|i| { let k = Fr::rand(&mut OsRng); let r = (old[i] * k).into_affine(); (r, k + challenge(at, name, i, old[i], &new, r) * x[i]) }).collect();
        Share { name: name.into(), new, pf }
    }
    fn ok(&self, at: &[u8; 32], old: &[G1Affine]) -> bool {
        self.new.len() == old.len() && self.pf.len() == old.len() && (0..old.len()).all(|i| {
            let (r, z) = self.pf[i];
            !self.new[i].is_zero() && old[i] * z == r + self.new[i] * challenge(at, &self.name, i, old[i], &self.new, r)
        })
    }
    fn line(&self) -> String { format!("{} {} {}", hex(self.name.as_bytes()), hex(&bytes(&self.new)), hex(&bytes(&self.pf))) }
    fn parse(s: &str) -> Option<Share> {
        let [n, a, b] = s.split(' ').collect::<Vec<_>>()[..] else { return None };
        let (a, b, name) = (unhex(a)?, unhex(b)?, String::from_utf8(unhex(n)?).ok()?);
        // Length fields are checked before the decoder sees them.
        let k = a.len().checked_sub(8)? / 32;
        if !(k == 1 || k == 3) || a.len() != 8 + 32 * k || b.len() != 8 + 64 * k || a[..8] != (k as u64).to_le_bytes() || b[..8] != (k as u64).to_le_bytes() || !name_ok(&name) { return None; }
        let s = Share { name, new: CanonicalDeserialize::deserialize_compressed(&a[..]).ok()?, pf: CanonicalDeserialize::deserialize_compressed(&b[..]).ok()? };
        Some(s)
    }
    /// The receipt a participant keeps: if this line is in the transcript, the contribution was counted.
    pub fn receipt(&self) -> String { hex(&Sha256::digest(self.line())) }
}
fn name_ok(s: &str) -> bool { !s.is_empty() && s.len() <= 100 && !s.chars().any(char::is_control) }

/// Points of phase 1; n: the circuit's domain size.
#[derive(Clone)]
struct Powers { n: usize, tau: Vec<G1Affine>, tau2: Vec<G2Affine>, alpha: Vec<G1Affine>, beta: Vec<G1Affine>, beta2: G2Affine }
impl Powers {
    fn one(n: usize) -> Self { let (g, h) = (G1Affine::generator(), G2Affine::generator()); Powers { n, tau: vec![g; 2 * n - 1], tau2: vec![h; n], alpha: vec![g; n], beta: vec![g; n], beta2: h } }
    fn tip(&self) -> Vec<G1Affine> { vec![self.tau[1], self.alpha[0], self.beta[0]] }
    fn mix(&self, t: Fr, a: Fr, b: Fr) -> Self {
        let p = powers(t, 2 * self.n - 1);
        let g1 = |v: &[G1Affine], k: Fr| G1::normalize_batch(&par(v, |i, x| *x * (p[i] * k)));
        Powers { n: self.n, tau: g1(&self.tau, Fr::one()), tau2: G2::normalize_batch(&par(&self.tau2, |i, x| *x * p[i])), alpha: g1(&self.alpha, a), beta: g1(&self.beta, b), beta2: (self.beta2 * b).into_affine() }
    }
    fn ok(&self) -> bool {
        let (g, h) = (G1Affine::generator(), G2Affine::generator());
        if self.tau[0] != g || self.tau2[0] != h || self.tip().iter().any(|p| p.is_zero()) { return false; }
        let r = dice(self.n - 1);
        let (hi, lo) = (G2::msm_unchecked(&self.tau2[1..], &r).into_affine(), G2::msm_unchecked(&self.tau2[..self.n - 1], &r).into_affine());
        same(self.tau[1], h, g, self.tau2[1]) && same(self.beta[0], h, g, self.beta2) && same(g, hi, self.tau[1], lo)
            && chain(&self.tau, self.tau2[1]) && chain(&self.alpha, self.tau2[1]) && chain(&self.beta, self.tau2[1])
    }
    fn write(&self) -> Vec<u8> {
        let mut b = vec![];
        for p in self.tau.iter().chain(&self.alpha).chain(&self.beta) { p.serialize_uncompressed(&mut b).unwrap(); }
        for p in self.tau2.iter().chain([&self.beta2]) { p.serialize_uncompressed(&mut b).unwrap(); }
        b
    }
    fn read(n: usize, b: &[u8]) -> Option<Self> {
        let k = 4 * n - 1;
        if b.len() != k * 64 + (n + 1) * 128 { return None; }
        let (x, y) = b.split_at(k * 64);
        // the decoder checks curve and subgroup
        let mut a = par(&x.chunks(64).collect::<Vec<_>>(), |_, c| G1Affine::deserialize_uncompressed(*c).ok()).into_iter().collect::<Option<Vec<_>>>()?;
        let mut t = par(&y.chunks(128).collect::<Vec<_>>(), |_, c| G2Affine::deserialize_uncompressed(*c).ok()).into_iter().collect::<Option<Vec<_>>>()?;
        let (beta, alpha, beta2) = (a.split_off(3 * n - 1), a.split_off(2 * n - 1), t.pop()?);
        Some(Powers { n, tau: a, tau2: t, alpha, beta, beta2 })
    }
}

/// The circuit's matrices, column by column
struct Shape { n: usize, inputs: usize, rows: usize, a: Vec<Vec<(usize, Fr)>>, b: Vec<Vec<(usize, Fr)>>, c: Vec<Vec<(usize, Fr)>> }
impl Shape {
    /// The same synthesis settings as the library's generator: the variable order must match the prover's.
    fn of<C: ConstraintSynthesizer<Fr>>(c: C) -> R<Shape> {
        let cs = ConstraintSystem::new_ref();
        cs.set_optimization_goal(OptimizationGoal::Constraints);
        cs.set_mode(SynthesisMode::Setup);
        c.generate_constraints(cs.clone()).map_err(|e| format!("cannot set up the program: {e}"))?;
        cs.finalize();
        let (m, inputs, rows) = (cs.to_matrices().ok_or("cannot set up the program")?, cs.num_instance_variables(), cs.num_constraints());
        let vars = inputs + cs.num_witness_variables();
        let cols = |m: &[Vec<(Fr, usize)>]| { let mut v = vec![vec![]; vars]; for (i, r) in m.iter().enumerate() { for (k, j) in r { v[*j].push((i, *k)); } } v };
        let (mut a, b, c) = (cols(&m.a), cols(&m.b), cols(&m.c));
        for (i, col) in a.iter_mut().enumerate().take(inputs) { col.push((rows + i, Fr::one())); }
        Ok(Shape { n: Radix2EvaluationDomain::<Fr>::new(rows + inputs).ok_or("program too large")?.size().max(2), inputs, rows, a, b, c })
    }
    fn id(&self) -> [u8; 32] {
        let mut h = Sha256::new();
        for x in [self.n, self.inputs, self.rows, self.a.len()] { h.update((x as u64).to_be_bytes()); }
        for col in self.a.iter().chain(&self.b).chain(&self.c) { h.update((col.len() as u64).to_be_bytes()); for (i, k) in col { h.update((*i as u64).to_be_bytes()); h.update(bytes(k)); } }
        h.finalize().into()
    }
    /// The circuit's key without knowing any secret, gamma = delta = 1.
    fn key(&self, p: &Powers) -> ProvingKey<Bn254> {
        let d = Radix2EvaluationDomain::<Fr>::new(self.n).unwrap();
        // the inverse transform of the powers of tau gives the Lagrange basis values at tau
        let up = |v: &[G1Affine]| { let mut x: Vec<G1> = v[..self.n].iter().map(|p| (*p).into()).collect(); d.ifft_in_place(&mut x); G1::normalize_batch(&x) };
        let (lt, la, lb) = (up(&p.tau), up(&p.alpha), up(&p.beta));
        let l2 = { let mut x: Vec<G2> = p.tau2.iter().map(|p| (*p).into()).collect(); d.ifft_in_place(&mut x); G2::normalize_batch(&x) };
        let g1 = |c: &[(usize, Fr)], l: &[G1Affine]| -> G1 { c.iter().map(|(i, k)| times(l[*i], k)).sum() };
        let a = G1::normalize_batch(&par(&self.a, |_, c| g1(c, &lt)));
        let b = G1::normalize_batch(&par(&self.b, |_, c| g1(c, &lt)));
        let b2 = G2::normalize_batch(&par(&self.b, |_, c| c.iter().map(|(i, k)| times(l2[*i], k)).sum::<G2>()));
        let mut abc = G1::normalize_batch(&par(&self.a, |j, a| g1(a, &lb) + g1(&self.b[j], &la) + g1(&self.c[j], &lt)));
        let l = abc.split_off(self.inputs);
        let h = G1::normalize_batch(&(0..self.n - 1).map(|i| G1::from(p.tau[i + self.n]) - p.tau[i]).collect::<Vec<_>>());
        ProvingKey { vk: VerifyingKey { alpha_g1: p.alpha[0], beta_g2: p.beta2, gamma_g2: G2Affine::generator(), delta_g2: G2Affine::generator(), gamma_abc_g1: abc }, beta_g1: p.beta[0], delta_g1: G1Affine::generator(), a_query: a, b_g1_query: b, b_g2_query: b2, h_query: h, l_query: l }
    }
}
impl Shape {
    /// Is `k` the key of this circuit made from these points with delta `k.delta`? It does not rebuild the key: it compares a random combination of each
    /// query with the value at tau of the single polynomial giving the same sum. A wrong point escapes with probability ~2^-128.
    fn fits(&self, p: &Powers, k: &ProvingKey<Bn254>) -> bool {
        let (g, h, vars) = (G1Affine::generator(), G2Affine::generator(), self.a.len());
        if [k.a_query.len(), k.b_g1_query.len(), k.b_g2_query.len(), k.vk.gamma_abc_g1.len() + k.l_query.len()] != [vars; 4] || k.vk.gamma_abc_g1.len() != self.inputs || k.h_query.len() != self.n - 1 { return false; }
        if k.vk.alpha_g1 != p.alpha[0] || k.beta_g1 != p.beta[0] || k.vk.beta_g2 != p.beta2 || k.vk.gamma_g2 != h || k.delta_g1.is_zero() || !same(k.delta_g1, h, g, k.vk.delta_g2) { return false; }
        let (d, s) = (Radix2EvaluationDomain::<Fr>::new(self.n).unwrap(), dice(vars));
        // coefficients of the polynomial sum(s_j * column_j); columns outside from..to do not take part
        let mix = |m: &[Vec<(usize, Fr)>], from: usize, to: usize| { let mut w = vec![Fr::zero(); self.n]; for j in from..to { for (i, c) in &m[j] { w[*i] += *c * s[j]; } } d.ifft_in_place(&mut w); w };
        let at = |v: &[G1Affine], c: &[Fr]| G1::msm_unchecked(&v[..self.n], c);
        let abc = |from, to| (at(&p.beta, &mix(&self.a, from, to)) + at(&p.alpha, &mix(&self.b, from, to)) + at(&p.tau, &mix(&self.c, from, to))).into_affine();
        let (a, b, i) = (mix(&self.a, 0, vars), mix(&self.b, 0, vars), self.inputs);
        let r = dice(self.n - 1);
        let high = (G1::msm_unchecked(&p.tau[self.n..], &r) - G1::msm_unchecked(&p.tau[..self.n - 1], &r)).into_affine();
        G1::msm_unchecked(&k.a_query, &s) == at(&p.tau, &a) && G1::msm_unchecked(&k.b_g1_query, &s) == at(&p.tau, &b)
            && G2::msm_unchecked(&k.b_g2_query, &s) == G2::msm_unchecked(&p.tau2, &b)
            && msm(&k.vk.gamma_abc_g1, &s[..i]) == abc(0, i)
            && same(msm(&k.l_query, &s[i..]), k.vk.delta_g2, abc(i, vars), h) && same(msm(&k.h_query, &r), k.vk.delta_g2, high, h)
    }
}
/// Most coefficients are small or the negative of something small; multiplying by a short number is cheap.
fn times<A: AffineRepr<ScalarField = Fr>>(p: A, k: &Fr) -> A::Group { let m = -*k; if m.into_bigint() < k.into_bigint() { -p.mul_bigint(m.into_bigint()) } else { p.mul_bigint(k.into_bigint()) } }

/// Phase 2 contribution: multiplies delta by x and divides h and l.
fn turn(k: &mut ProvingKey<Bn254>, x: Fr) {
    let y = x.inverse().unwrap();
    k.delta_g1 = (k.delta_g1 * x).into_affine();
    k.vk.delta_g2 = (k.vk.delta_g2 * x).into_affine();
    for q in [&mut k.h_query, &mut k.l_query] { *q = G1::normalize_batch(&par(q, |_, p| *p * y)); }
}
fn fresh() -> Fr { loop { let x = Fr::rand(&mut OsRng); if !x.is_zero() { return x; } } }
/// A program's setup folder: `program.zk`, `setup.txt` (transcript), `powers.bin` (end of phase 1), and `key.pk` in phase 2.
pub struct Setup { shape: Shape, pub one: Vec<Share>, pub two: Vec<Share>, /** has phase 2 started */ pub turned: bool, powers: Powers, key: Option<ProvingKey<Bn254>> }
impl Setup {
    pub fn new(l: &Lang) -> R<Setup> { Self::of(Circuit::empty(l.clone())) }
    pub fn of<C: ConstraintSynthesizer<Fr>>(c: C) -> R<Setup> { let shape = Shape::of(c)?; Ok(Setup { powers: Powers::one(shape.n), shape, one: vec![], two: vec![], turned: false, key: None }) }
    /// Hash of the transcript up to here; a new contribution is bound to it.
    fn at(&self, one: usize, two: Option<usize>) -> [u8; 32] {
        let mut h: [u8; 32] = Sha256::new().chain_update(b"zkp-setup-v1|").chain_update(self.shape.id()).finalize().into();
        let mut add = |s: String| h = Sha256::new().chain_update(h).chain_update(s).finalize().into();
        for s in &self.one[..one] { add(format!("1 {}", s.line())); }
        if let Some(k) = two { add("next".into()); for s in &self.two[..k] { add(format!("2 {}", s.line())); } }
        h
    }
    /// Adds one's own contribution to the current phase. The secret numbers live only in this function's memory and are not stored.
    pub fn add(&mut self, name: &str) -> R<Share> {
        if !name_ok(name) { return Err("name is empty, too long or damaged".into()); }
        if !self.turned {
            let x = [fresh(), fresh(), fresh()];
            let s = Share::new(&self.at(self.one.len(), None), name, &self.powers.tip(), &x);
            self.powers = self.powers.mix(x[0], x[1], x[2]);
            self.one.push(s.clone());
            return Ok(s);
        }
        let at = self.at(self.one.len(), Some(self.two.len()));
        let (x, k) = (fresh(), self.key.as_mut().unwrap());
        let s = Share::new(&at, name, &[k.delta_g1], &[x]);
        turn(k, x);
        self.two.push(s.clone());
        Ok(s)
    }
    /// Closes phase 1; no contributions can be added to it afterwards.
    #[allow(clippy::should_implement_trait)]
    pub fn next(&mut self) -> R<()> {
        if self.turned { return Err("already in phase 2".into()); }
        if self.one.is_empty() { return Err("nobody took part in phase 1".into()); }
        (self.key, self.turned) = (Some(self.shape.key(&self.powers)), true);
        Ok(())
    }
    /// Checks the whole transcript and the final points from scratch.
    fn verify(&self) -> R<()> {
        let mut old = Powers::one(2).tip();
        for (i, s) in self.one.iter().enumerate() { if !s.ok(&self.at(i, None), &old) { return Err(format!("the phase 1 contribution of {} does not check out", s.name)); } old = s.new.clone(); }
        if self.powers.tip() != old || !self.powers.ok() { return Err("the phase 1 points do not match the transcript".into()); }
        if !self.turned { return Ok(()); }
        if self.one.is_empty() { return Err("nobody took part in phase 1".into()); }
        let k = self.key.as_ref().unwrap();
        let mut old = vec![G1Affine::generator()];
        for (i, s) in self.two.iter().enumerate() { if !s.ok(&self.at(self.one.len(), Some(i)), &old) { return Err(format!("the phase 2 contribution of {} does not check out", s.name)); } old = s.new.clone(); }
        if k.delta_g1 != old[0] || !self.shape.fits(&self.powers, k) { return Err("the key does not match the transcript or the program".into()); }
        Ok(())
    }
    pub fn save(&self, dir: &Path) -> R<()> {
        // the transcript is written last; an unfinished write shows up in the check
        let put = |n: &str, b: Vec<u8>| { let t = dir.join(format!(".{n}.tmp")); std::fs::write(&t, b).and_then(|_| std::fs::rename(&t, dir.join(n))).map_err(|e| format!("{}: {e}", dir.join(n).display())) };
        if let Some(k) = &self.key { let mut b = vec![]; k.serialize_uncompressed(&mut b).unwrap(); put("key.pk", b)?; }
        put("powers.bin", self.powers.write())?;
        let mut t = "zkp-setup-v1\n".to_string();
        for s in &self.one { t += &format!("1 {}\n", s.line()); }
        if self.turned { t += "next\n"; }
        for s in &self.two { t += &format!("2 {}\n", s.line()); }
        put("setup.txt", t.into_bytes())
    }
    /// Reads the folder and checks it fully; a setup that fails is not opened.
    pub fn load(l: &Lang, dir: &Path) -> R<Setup> {
        let read = |n: &str| std::fs::read(dir.join(n)).map_err(|e| format!("{}: {e}", dir.join(n).display()));
        let mut s = Setup::new(l)?;
        let t = String::from_utf8(read("setup.txt")?).map_err(|_| "setup.txt is damaged")?;
        let mut it = t.lines();
        if it.next() != Some("zkp-setup-v1") { return Err("setup.txt is damaged".into()); }
        for x in it {
            match x.split_once(' ') {
                None if x == "next" && !s.turned => s.turned = true,
                Some(("1", r)) if !s.turned => s.one.push(Share::parse(r).filter(|s| s.new.len() == 3).ok_or("damaged transcript line")?),
                Some(("2", r)) if s.turned => s.two.push(Share::parse(r).filter(|s| s.new.len() == 1).ok_or("damaged transcript line")?),
                _ => return Err("damaged transcript line".into()),
            }
        }
        s.powers = Powers::read(s.shape.n, &read("powers.bin")?).ok_or("powers.bin is damaged")?;
        if s.turned { s.key = Some(lang::keys(&read("key.pk")?).ok_or("key.pk is damaged")?.pk); }
        s.verify()?;
        Ok(s)
    }
    /// The finished key, if at least one person took part in each phase.
    pub fn done(&self) -> R<&ProvingKey<Bn254>> { if self.two.is_empty() { Err("the setup is not finished: at least one person must take part in each phase".into()) } else { Ok(self.key.as_ref().unwrap()) } }
    /// The verification part of the finished key, in the form used in `job.txt`
    pub fn vk(&self) -> R<Vec<u8>> { Ok(bytes(&self.done()?.vk)) }
    /// Those who took part in both phases. Someone in only one phase is no guarantee alone: a person knowing the secrets of the other could forge proofs.
    pub fn both(&self) -> Vec<String> {
        let mut v: Vec<_> = self.one.iter().filter(|a| self.two.iter().any(|b| a.name == b.name)).map(|a| a.name.clone()).collect();
        v.sort();
        v.dedup();
        v
    }
    /// Names of the participants and their phases, for people
    pub fn makers(&self) -> Vec<String> {
        let both = self.both();
        let only = |v: &[Share], k: u8| v.iter().filter(|x| !both.contains(&x.name)).map(|x| format!("{} (phase {k} only)", x.name)).collect::<Vec<_>>();
        let mut all = [both.clone(), only(&self.one, 1), only(&self.two, 2)].concat();
        all.dedup();
        all
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use ark_ec::PrimeGroup;
    use ark_std::rand::SeedableRng;
    fn small() -> Lang { Lang::parse("secret a\npublic b\nassert a * a == b\nassert a < 1000\noutput y = a + 1").unwrap() }
    /// With known secret numbers it gives the same key as the library's own generator, bit for bit.
    #[test]
    fn the_key_equals_the_librarys_own() {
        for l in [small(), Lang::parse(lang::AGE).unwrap()] {
            let c = Circuit::empty(l);
            let s = Shape::of(c.clone()).unwrap();
            let (a, b, d) = (fresh(), fresh(), fresh());
            let rng = ark_std::rand::rngs::StdRng::seed_from_u64(5);
            let t = Radix2EvaluationDomain::<Fr>::new(s.n).unwrap().sample_element_outside_domain(&mut rng.clone());
            let want = ark_groth16::Groth16::<Bn254>::generate_parameters_with_qap(c, a, b, Fr::one(), d, G1::generator(), G2::generator(), &mut rng.clone()).unwrap();
            let p = Powers::one(s.n).mix(t, a, b);
            assert!(p.ok());
            let base = s.key(&p);
            let mut k = base.clone();
            turn(&mut k, d);
            assert!(k == want && s.fits(&p, &k) && s.fits(&p, &base));
        }
    }
    #[test]
    fn altered_points_are_caught() {
        let s = Setup::new(&small()).unwrap();
        let p = s.powers.mix(fresh(), fresh(), fresh());
        assert!(p.ok());
        let n = p.n;
        let g = G1Affine::generator();
        let bad = |f: &dyn Fn(&mut Powers)| { let mut q = p.clone(); f(&mut q); assert!(!q.ok()); };
        for i in [0, 1, 2, n, 2 * n - 2] { bad(&|q| q.tau[i] = (g * fresh()).into_affine()); }
        for i in [0, 1, n - 1] { bad(&|q| q.alpha[i] = G1Affine::zero()); bad(&|q| q.beta[i] = (q.beta[i] + g).into_affine()); bad(&|q| q.tau2[i] = (q.tau2[i] + G2Affine::generator()).into_affine()); }
        bad(&|q| q.beta2 = G2Affine::generator());
        let b = p.write();
        assert!(Powers::read(n, &b).unwrap().ok() && Powers::read(n, &b[1..]).is_none() && Powers::read(2 * n, &b).is_none());
        // Phase 2: changing delta without dividing the queries, moving a point, changing another field
        let base = s.shape.key(&p);
        let mut k = base.clone();
        turn(&mut k, fresh());
        assert!(s.shape.fits(&p, &k));
        let bad = |f: &dyn Fn(&mut ProvingKey<Bn254>)| { let mut q = k.clone(); f(&mut q); assert!(!s.shape.fits(&p, &q)); };
        bad(&|q| q.h_query = base.h_query.clone());
        bad(&|q| q.l_query[0] = g);
        bad(&|q| q.delta_g1 = g);
        bad(&|q| q.vk.delta_g2 = G2Affine::zero());
        bad(&|q| q.a_query[1] = g);
        bad(&|q| q.b_g1_query[3] = (q.b_g1_query[3] + g).into_affine());
        bad(&|q| q.b_g2_query[3] = (q.b_g2_query[3] + G2Affine::generator()).into_affine());
        bad(&|q| q.vk.alpha_g1 = g);
        bad(&|q| q.beta_g1 = g);
        bad(&|q| q.vk.beta_g2 = G2Affine::generator());
        bad(&|q| { let x = q.vk.gamma_abc_g1.pop().unwrap(); q.l_query.insert(0, x); });
        bad(&|q| q.l_query.swap(0, 1));
        bad(&|q| q.vk.gamma_g2 = (q.vk.gamma_g2 * fresh()).into_affine());
        bad(&|q| q.vk.gamma_abc_g1[1] = g);
        bad(&|q| { q.h_query.pop(); });
    }
}
