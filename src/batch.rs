//! Verifies pending Groth16 proofs in a single equation. This is a known technique (a random linear combination), not a novelty.
//!
//! One proof: `e(A,B) = e(α,β) e(L,γ) e(C,δ)`, `L = L0 + Σ input_j Γ_j`. `n` proofs are summed with random 128-bit `r_i`:
//! `Π e(r_i A_i, B_i) = e(Σr α, β) e(Σ r_i L_i, γ) e(Σ r_i C_i, δ)`. If even one is wrong, equality holds with probability at most 2^-128.
//! One Miller loop per proof remains; the final exponentiation and the input products are shared. Different circuits join the same sum (three pairs per circuit).
use crate::zk::{Keys, PROOF};
use ark_bn254::{Bn254, Fr, G1Affine, G1Projective, G2Affine};
use ark_ec::{pairing::Pairing, AffineRepr, CurveGroup, VariableBaseMSM};
use ark_ff::Field;
use ark_groth16::Proof;
use ark_serialize::CanonicalDeserialize;
use std::{collections::{HashMap, HashSet}, sync::{Arc, Condvar, Mutex}};

/// At most this many proofs at once: more gains little, while one bad proof makes all of them be rechecked.
pub const MOST: usize = 16;
/// Below this a batch does not pay off (measured: 1.5x slower with one proof, break-even with two).
const FEW: usize = 3;
/// After a batch with a bad proof, this many proofs are checked one by one; consecutive bad batches double the gap, a good batch resets it.
/// The gap is counted in proofs, not time: whoever wants to keep batching off must send a number of stamped bad proofs proportional to the load.
pub const PAUSE: (u32, u32) = (16, 256);
/// `fixed`: the constant part of `L` (`L0` and, if any, the network's ring).
pub struct Check { k: &'static Keys, fixed: G1Projective, pubs: Vec<Fr>, p: Proof<Bn254> }
impl Check {
    /// Points are checked here to be on the curve and in the right subgroup. `own`: expected number of variable inputs.
    pub fn new(k: &'static Keys, fixed: G1Projective, own: usize, pubs: &[Fr], proof: &[u8]) -> Option<Check> {
        if pubs.len() != own || proof.len() != PROOF { return None; }
        Some(Check { k, fixed, pubs: pubs.to_vec(), p: Proof::deserialize_compressed(proof).ok()? })
    }
    /// A circuit whose inputs are all variable
    pub fn plain(k: &'static Keys, pubs: &[Fr], proof: &[u8]) -> Option<Check> { let g = &k.vk.vk.gamma_abc_g1; Check::new(k, g[0].into_group(), g.len() - 1, pubs, proof) }
}
/// Are they all valid? `false` does not say which one is bad.
pub fn all_ok(v: &[Check]) -> bool {
    let (mut a, mut b): (Vec<G1Affine>, Vec<G2Affine>) = (vec![], vec![]);
    let r: Vec<Fr> = v.iter().map(|_| Fr::from(rand::Rng::gen::<u128>(&mut rand::rngs::OsRng))).collect();
    let mut left: Vec<usize> = (0..v.len()).collect();
    for (x, r) in v.iter().zip(&r) { a.push((x.p.a * r).into_affine()); b.push(x.p.b); }
    while let Some(&i) = left.first() {
        let one = &v[i];
        let (same, rest): (Vec<usize>, Vec<usize>) = left.into_iter().partition(|j| std::ptr::eq(v[*j].k, one.k) && v[*j].fixed == one.fixed && v[*j].pubs.len() == one.pubs.len());
        left = rest;
        let vk = &one.k.vk.vk;
        let sum: Fr = same.iter().map(|j| r[*j]).sum();
        let pubs: Vec<Fr> = (0..one.pubs.len()).map(|c| same.iter().map(|j| r[*j] * v[*j].pubs[c]).sum()).collect();
        let l = one.fixed * sum + G1Projective::msm(&vk.gamma_abc_g1[1..1 + pubs.len()], &pubs).unwrap();
        let c = G1Projective::msm(&same.iter().map(|j| v[*j].p.c).collect::<Vec<_>>(), &same.iter().map(|j| r[*j]).collect::<Vec<_>>()).unwrap();
        for (x, y) in [(vk.alpha_g1 * sum, vk.beta_g2), (l, vk.gamma_g2), (c, vk.delta_g2)] { a.push((-x).into_affine()); b.push(y); }
    }
    let f = Bn254::multi_miller_loop(a, b);
    Bn254::final_exponentiation(f).is_some_and(|t| t.0 == <Bn254 as Pairing>::TargetField::ONE)
}

type Id = [u8; 32];
/// Jobs waiting at the gate that can join a batch. A job that passes the gate also takes the waiting jobs with the most work into its own batch; those find their verdict ready when their turn comes.
/// `T`: the job itself; decoding a proof is expensive, so only the job that passes the gate decodes it.
pub struct Line<T> { st: Mutex<St<T>>, cv: Condvar, /** how many batches, and how many proofs in them */ pub made: Mutex<(u64, u64)> }
struct St<T> { wait: HashMap<Id, (u32, Arc<T>, usize)>, run: HashSet<Id>, /** number of proofs to check one by one; the next gap */ rest: (u32, u32) }
impl<T> Default for Line<T> { fn default() -> Self { Line { st: Mutex::new(St { wait: HashMap::new(), run: HashSet::new(), rest: (0, PAUSE.0) }), cv: Condvar::new(), made: Default::default() } } }
/// A job that stops waiting (accepted, rejected, timed out) leaves the queue. Two requests may wait for the same job.
pub struct Waiting<'a, T>(&'a Line<T>, Id);
impl<T> Drop for Waiting<'_, T> {
    fn drop(&mut self) {
        let mut s = self.0.st.lock().unwrap();
        if let Some(x) = s.wait.get_mut(&self.1) { x.2 -= 1; if x.2 == 0 { s.wait.remove(&self.1); } }
    }
}
/// Jobs being verified; released even on panic.
pub struct Running<'a, T> { l: &'a Line<T>, pub jobs: Vec<(Id, Arc<T>)> }
impl<T> Drop for Running<'_, T> {
    fn drop(&mut self) { let mut s = self.l.st.lock().unwrap(); for j in &self.jobs { s.run.remove(&j.0); } drop(s); self.l.cv.notify_all(); }
}
impl<T> Line<T> {
    pub fn join(&self, id: Id, effort: u32, job: &Arc<T>) -> Waiting<'_, T> {
        let mut s = self.st.lock().unwrap();
        let x = s.wait.entry(id).or_insert((effort, job.clone(), 0));
        (x.0, x.2) = (x.0.max(effort), x.2 + 1);
        Waiting(self, id)
    }
    pub fn waiting(&self) -> usize { self.st.lock().unwrap().wait.len() }
    pub fn running(&self, id: &Id) -> bool { self.st.lock().unwrap().run.contains(id) }
    /// Waits for a job verified by someone else to finish. Must not be called while holding a place at the gate.
    pub fn settle(&self, id: &Id) { let mut s = self.st.lock().unwrap(); while s.run.contains(id) { s = self.cv.wait(s).unwrap(); } }
    /// Takes `id` and those joining it from the queue; `None`: someone else is verifying it right now. `known`: jobs with a known verdict are not taken.
    pub fn lead(&self, id: Id, job: &Arc<T>, known: impl Fn(&Id) -> bool) -> Option<Running<'_, T>> {
        let mut s = self.st.lock().unwrap();
        if !s.run.insert(id) { return None; }
        let mut jobs = vec![(id, job.clone())];
        if s.rest.0 > 0 { s.rest.0 -= 1; } else {
            let mut v: Vec<_> = s.wait.iter().filter(|(k, _)| !s.run.contains(*k) && !known(k)).map(|(k, x)| (x.0, *k, x.1.clone())).collect();
            v.sort_by_key(|x| std::cmp::Reverse(x.0));
            if v.len() + 1 >= FEW { for (_, k, j) in v.into_iter().take(MOST - 1) { s.run.insert(k); jobs.push((k, j)); } }
        }
        Some(Running { l: self, jobs })
    }
    /// The outcome of the batch; decides when the next batch may form.
    pub fn done(&self, ok: bool) {
        let r = &mut self.st.lock().unwrap().rest;
        *r = if ok { (r.0, PAUSE.0) } else { (r.0.max(r.1), (2 * r.1).min(PAUSE.1)) };
    }
    /// Never form a batch (for comparative measurement).
    pub fn never(&self) { self.st.lock().unwrap().rest.0 = u32::MAX; }
}
