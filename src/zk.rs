//! Poseidon, Merkle and seven circuits: SPEND, BURN, two kinds of ROLL, CLAIM, payment split (Split) and root refresh (Fresh).
use ark_bn254::{Bn254, Fr};
use ark_crypto_primitives::crh::{
    poseidon::{constraints::{CRHGadget, CRHParametersVar}, CRH},
    CRHScheme, CRHSchemeGadget,
};
use ark_crypto_primitives::sponge::poseidon::{find_poseidon_ark_and_mds, PoseidonConfig};
use ark_ff::{BigInteger, Field, PrimeField, Zero};
use ark_groth16::{prepare_verifying_key, Groth16, PreparedVerifyingKey, Proof, ProvingKey};
use ark_r1cs_std::{R1CSVar, alloc::AllocVar, boolean::Boolean, eq::EqGadget, fields::{fp::FpVar, FieldVar}, select::CondSelectGadget, prelude::ToBitsGadget};
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystemRef, SynthesisError};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_snark::SNARK;
use ark_std::rand::{rngs::StdRng, SeedableRng};
use std::sync::OnceLock;

pub const SLOTS: usize = 8;
pub const DEPTH: usize = 14;
pub type Res<T> = Result<T, SynthesisError>;
pub type V = FpVar<Fr>;

pub fn cfg() -> &'static PoseidonConfig<Fr> {
    static C: OnceLock<PoseidonConfig<Fr>> = OnceLock::new();
    C.get_or_init(|| {
        let (ark, mds) = find_poseidon_ark_and_mds::<Fr>(254, 2, 8, 57, 0);
        PoseidonConfig::new(8, 57, 5, mds, ark, 2, 1)
    })
}
/// Domain-separated hash. dom: 1 account, 2 state, 3 reservation, 4 nullifier, 5 closing mark, 6 padding, 7 tree, 8 closed slot, 9 batch burn, 24 suggested wait (not in a circuit), 25-26 joint signature (`attest.rs`)
pub fn h(dom: u64, xs: &[Fr]) -> Fr {
    let (p, mut s, mut at) = (fast(), [Fr::zero(); 3], 1);
    s[1] = Fr::from(dom);
    for x in xs {
        if at == 2 { p.permute(&mut s); at = 0; }
        at += 1;
        s[at] += x;
    }
    p.permute(&mut s);
    s[1]
}
/// The library hash used by the circuits; `h` must give the same value (`tests/growth.rs`).
pub fn h_slow(dom: u64, xs: &[Fr]) -> Fr {
    let mut v = vec![Fr::from(dom)];
    v.extend_from_slice(xs);
    CRH::<Fr>::evaluate(cfg(), v).unwrap()
}
/// The same permutation with fewer multiplications. In a partial round the S-box touches only the first element; the constant added to the others and
/// the matrix applied can therefore be moved to the next round (the known optimisation from the Poseidon paper). A partial round takes 5 multiplications instead of 9.
struct Fast { full: [[Fr; 3]; 8], mds: [[Fr; 3]; 3], /** constant of the first element, first row, rest of the first column */ part: Vec<(Fr, [Fr; 3], [Fr; 2])>, /** the 2x2 remainder applied at the end */ rest: [[Fr; 2]; 2] }
fn fast() -> &'static Fast {
    static F: OnceLock<Fast> = OnceLock::new();
    F.get_or_init(|| {
        let c = cfg();
        let m: [[Fr; 3]; 3] = std::array::from_fn(|i| std::array::from_fn(|j| c.mds[i][j]));
        let ark = |r: usize| -> [Fr; 3] { std::array::from_fn(|i| c.ark[r][i]) };
        let (half, partial) = (c.full_rounds / 2, c.partial_rounds);
        let (mut carry, mut d, mut part) = ([Fr::zero(); 3], [[Fr::from(1u64), Fr::zero()], [Fr::zero(), Fr::from(1u64)]], vec![]);
        for r in half..half + partial {
            let k: [Fr; 3] = std::array::from_fn(|i| ark(r)[i] + carry[i]);
            carry = std::array::from_fn(|i| m[i][1] * k[1] + m[i][2] * k[2]);
            // a = m * [1, d]; a = [1, d'] * sparse
            let a: [[Fr; 3]; 3] = std::array::from_fn(|i| [m[i][0], m[i][1] * d[0][0] + m[i][2] * d[1][0], m[i][1] * d[0][1] + m[i][2] * d[1][1]]);
            d = [[a[1][1], a[1][2]], [a[2][1], a[2][2]]];
            let det = (d[0][0] * d[1][1] - d[0][1] * d[1][0]).inverse().unwrap();
            part.push((k[0], a[0], [(d[1][1] * a[1][0] - d[0][1] * a[2][0]) * det, (d[0][0] * a[2][0] - d[1][0] * a[1][0]) * det]));
        }
        let mut full: [[Fr; 3]; 8] = std::array::from_fn(|r| ark(if r < half { r } else { r + partial }));
        for i in 0..3 { full[half][i] += carry[i]; }
        Fast { full, mds: m, part, rest: d }
    })
}
impl Fast {
    fn permute(&self, s: &mut [Fr; 3]) {
        let pow5 = |x: Fr| x.square().square() * x;
        for (r, k) in self.full.iter().enumerate() {
            if r == 4 {
                for (k, row, col) in &self.part {
                    let x = pow5(s[0] + k);
                    s[0] = Fr::sum_of_products(row, &[x, s[1], s[2]]);
                    s[1] += col[0] * x;
                    s[2] += col[1] * x;
                }
                let t = [s[1], s[2]];
                for i in 0..2 { s[i + 1] = Fr::sum_of_products(&self.rest[i], &t); }
            }
            let t: [Fr; 3] = std::array::from_fn(|i| pow5(s[i] + k[i]));
            for i in 0..3 { s[i] = Fr::sum_of_products(&self.mds[i], &t); }
        }
    }
}
pub fn hv(cs: &ConstraintSystemRef<Fr>, dom: u64, xs: &[V]) -> Res<V> {
    let p = CRHParametersVar::<Fr>::new_constant(cs.clone(), cfg())?;
    let mut v = vec![V::constant(Fr::from(dom))];
    v.extend_from_slice(xs);
    CRHGadget::<Fr>::evaluate(&p, &v)
}

pub fn acct(sk: Fr) -> Fr { h(1, &[sk]) }
pub fn state(sk: Fr, b: u64, r: Fr) -> Fr { h(2, &[sk, b.into(), r]) }
/// zone: bit mask of a subset of relays; hidden inside the reservation.
/// w: value per slot; hidden as well.
pub fn resv(sk: Fr, rid: Fr, zone: u64, w: u64) -> Fr { h(3, &[sk, rid, zone.into(), w.into()]) }
/// Slot values: `w` packs the unit u and a shape bit into one field. Without the bit each of the 8 slots is worth u; with it, u, 2u, 4u, ..., 128u.
/// The shape is hidden like the unit. In the second, one slot can pay 128/255 of the collateral; in the first, 1/8.
pub const GEO: u64 = 1 << 48;
pub fn weight(w: u64, i: usize) -> u64 { let u = w & (GEO - 1); if w & GEO == 0 { u } else { u << i } }
/// A reservation can be used for this many epochs after it was opened. From bit 49 up, `w` holds the opening epoch.
pub const LIFE: u64 = 63;
pub const EPOCHS: u64 = 1 << 15;
pub fn born_at(w: u64, epoch: u64) -> u64 { assert!(epoch < EPOCHS); w | epoch << 49 }
pub fn born(w: u64) -> u64 { w >> 49 }
pub fn total(w: u64) -> u64 { (0..SLOTS).map(|i| weight(w, i)).sum() }
/// (unit, shape bit). The unit's range must be checked here too: otherwise a flat w could be opened as a doubling w with a negative unit.
/// Hidden opening epoch: 0 <= now - born <= LIFE. The relay sees only `now`.
fn age_var(cs: &ConstraintSystemRef<Fr>, native: u64, now: &V) -> Res<V> {
    let b = wit(cs, born(native).into())?;
    small(cs, &(now - &b), 6)?;
    Ok(b)
}
fn unpack(cs: &ConstraintSystemRef<Fr>, native: u64, w: &V, born: &V) -> Res<(V, V)> {
    let g = V::from(Boolean::new_witness(cs.clone(), || Ok(native & GEO != 0))?);
    let u = w - &g * Fr::from(GEO) - born * Fr::from(2 * GEO);
    small(cs, &u, 41)?;
    Ok((u, g))
}
pub fn nullifier(sk: Fr, r: Fr, i: usize) -> Fr { h(4, &[sk, r, Fr::from(i as u64)]) }
pub fn dummy(sk: Fr, r: Fr, i: usize) -> Fr { h(6, &[sk, r, Fr::from(i as u64)]) }
/// Leaf of the closing list: the slot was finalised by spending or burning.
pub fn closed(nf: Fr, burned: bool) -> Fr { h(8, &[nf, burned.into()]) }
/// The 8 values of a BURN message in one leaf.
pub fn batch(z: &[Fr]) -> Fr { h(9, z) }

/// The receiver's payment request: this value is spent as the event. Only the receiver recognises itself.
pub fn invoice(sk: Fr, rho: Fr) -> Fr { h(12, &[sk, rho]) }
/// Commitment to the slot value; since s = blind(sk, nf), the same slot always gives the same commitment and a retry does not count as a fork.
pub fn value(w: u64, s: Fr) -> Fr { h(14, &[w.into(), s]) }
pub fn blind(sk: Fr, nf: Fr) -> Fr { h(15, &[sk, nf]) }
/// The value the relay votes on: event and commitment together.
pub fn mix(x: Fr, vc: Fr) -> Fr { h(16, &[x, vc]) }
/// Leaf of a single share of a payment in the closing list.
pub fn paid(nf: Fr, share: Fr) -> Fr { h(11, &[nf, share]) }
/// Payment event: the slot's two shares. `Split` shows that nothing is lost in the split.
pub fn split(l1: Fr, l2: Fr) -> Fr { h(17, &[l1, l2]) }
/// A single share: a units to the owner of request x. Without t, someone knowing the request could find the share by trial.
pub fn share(x: Fr, a: u64, t: Fr) -> Fr { h(21, &[x, a.into(), t]) }
/// Blinding of the shares: not random, so a retried payment produces the same event. `salt`: 0 for the receiver's share, the receiver's share for the change;
/// otherwise the change of different copies of one slot would fall into a single leaf and all but one would be lost.
pub fn share_blind(sk: Fr, nf: Fr, salt: Fr) -> Fr { h(22, &[sk, nf, salt]) }
/// Secret of the change request; a function of the slot, so a retried payment produces the same event.
pub fn change_rho(sk: Fr, nf: Fr) -> Fr { h(18, &[sk, nf]) }
/// Makes a share collectable once; it cannot be linked to the leaf.
pub fn omega(sk: Fr, leaf: Fr) -> Fr { h(13, &[sk, leaf]) }
pub const CLAIMS: usize = 8;
/// Request secret bound to a zone: a payment received with `invoice(sk, zoned(rho, Z))` can be spent only in Z without going through the account (`Pass`).
pub fn zoned(rho: Fr, zone: u64) -> Fr { h(23, &[rho, zone.into()]) }
/// Leaf of the list of roots; if the kind were mixed up, one list could stand in for the other.
pub fn anchor(kind: u8, root: Fr) -> Fr { anchor_with(kind, root, &mut h) }
pub fn anchor_with(kind: u8, root: Fr, h: &mut dyn FnMut(u64, &[Fr]) -> Fr) -> Fr { h(19, &[(kind as u64).into(), root]) }
/// Proofs show the root only through this commitment; its age stays hidden.
pub fn hide(root: Fr, s: Fr) -> Fr { h(20, &[root, s]) }

#[derive(Clone)]
pub struct Path { pub sib: [Fr; DEPTH], pub idx: usize }
impl Path { pub fn empty() -> Self { Path { sib: [Fr::zero(); DEPTH], idx: 0 } } }

/// An empty leaf is 0. The root and, if asked, the path.
pub fn tree(leaves: &[Fr], want: Option<usize>) -> (Fr, Path) {
    assert!(leaves.len() <= 1 << DEPTH);
    let mut path = Path { sib: [Fr::zero(); DEPTH], idx: want.unwrap_or(0) };
    let (mut lv, mut z) = (leaves.to_vec(), Fr::zero());
    for d in 0..DEPTH {
        path.sib[d] = *lv.get((path.idx >> d) ^ 1).unwrap_or(&z);
        let up = |l: &[Fr]| l.chunks(2).map(|c| h(7, &[c[0], *c.get(1).unwrap_or(&z)])).collect::<Vec<_>>();
        // large layers are split among cores; the piece size is even, so the result is the same
        let part = (lv.len() / std::thread::available_parallelism().map_or(1, |n| n.get().min(8)) + 2) & !1;
        lv = if lv.len() < 1024 { up(&lv) } else { std::thread::scope(|s| { let t: Vec<_> = lv.chunks(part).map(|c| s.spawn(|| up(c))).collect(); t.into_iter().flat_map(|t| t.join().unwrap()).collect() }) };
        z = h(7, &[z, z]);
    }
    (*lv.first().unwrap_or(&z), path)
}
/// Right edge of an append-only tree. Gives the same root as `tree`; adding k leaves takes ~k hashes, getting the root DEPTH.
#[derive(Clone)]
pub struct Frontier { pub n: usize, fill: [Fr; DEPTH + 1] }
impl Default for Frontier {
    fn default() -> Self {
        Self::new()
    }
}

impl Frontier {
    pub fn new() -> Self { Frontier { n: 0, fill: [Fr::zero(); DEPTH + 1] } }
    pub fn push(&mut self, leaf: Fr) { self.push_with(leaf, &mut h) }
    pub fn root(&self) -> Fr { self.root_with(&mut h) }
    /// Takes the hash from outside: while replaying a log the results may come from the side file (`tape.rs`).
    pub fn push_with(&mut self, leaf: Fr, h: &mut dyn FnMut(u64, &[Fr]) -> Fr) {
        assert!(self.n < 1 << DEPTH);
        let (mut cur, mut d) = (leaf, 0);
        while self.n >> d & 1 == 1 { cur = h(7, &[self.fill[d], cur]); d += 1; }
        self.fill[d] = cur;
        self.n += 1;
    }
    /// The same leaves without the first `half` (a power of two): the inner hashes of the right half are already here.
    pub fn later_half(&self, half: usize) -> Self {
        assert!(half.is_power_of_two() && self.n >= half && self.n < 2 * half);
        Frontier { n: self.n - half, fill: self.fill }
    }
    pub fn root_with(&self, h: &mut dyn FnMut(u64, &[Fr]) -> Fr) -> Fr {
        if self.n == 1 << DEPTH { return self.fill[DEPTH]; }
        // hashes of empty subtrees are constant and computed once
        static ZEROS: std::sync::OnceLock<[Fr; DEPTH]> = std::sync::OnceLock::new();
        let zeros = ZEROS.get_or_init(|| { let mut z = Fr::zero(); std::array::from_fn(|_| { let old = z; z = self::h(7, &[z, z]); old }) });
        let mut cur = Fr::zero();
        for d in 0..DEPTH { cur = if self.n >> d & 1 == 1 { h(7, &[self.fill[d], cur]) } else { h(7, &[cur, zeros[d]]) }; }
        cur
    }
}
pub fn root_var(cs: &ConstraintSystemRef<Fr>, leaf: &V, p: &Path) -> Res<V> {
    let mut cur = leaf.clone();
    for d in 0..DEPTH {
        let bit = Boolean::new_witness(cs.clone(), || Ok((p.idx >> d) & 1 == 1))?;
        let s = V::new_witness(cs.clone(), || Ok(p.sib[d]))?;
        let l = V::conditionally_select(&bit, &s, &cur)?;
        let r = V::conditionally_select(&bit, &cur, &s)?;
        cur = hv(cs, 7, &[l, r])?;
    }
    Ok(cur)
}
/// 0 <= v < 2^n; cheaper than range64.
pub fn small(cs: &ConstraintSystemRef<Fr>, v: &V, n: usize) -> Res<()> {
    let mut sum = V::zero();
    for i in 0..n { sum += V::from(Boolean::new_witness(cs.clone(), || Ok(v.value()?.into_bigint().get_bit(i)))?) * Fr::from(1u64 << i); }
    sum.enforce_equal(v)
}
fn range64(v: &V) -> Res<()> {
    for b in &v.to_bits_le()?[64..] { b.enforce_equal(&Boolean::FALSE)?; }
    Ok(())
}
pub fn wit(cs: &ConstraintSystemRef<Fr>, v: Fr) -> Res<V> { V::new_witness(cs.clone(), || Ok(v)) }
pub fn inp(cs: &ConstraintSystemRef<Fr>, v: Fr) -> Res<V> { V::new_input(cs.clone(), || Ok(v)) }

/// Public: reservation root, nf, zone, tag, value commitment. tag = hash of the one-time signing key; the event is not in the proof,
/// so the proof can be prepared before the event.
#[derive(Clone)]
pub struct Spend { pub sk: Fr, pub rid: Fr, pub i: usize, pub tag: Fr, pub root: Fr, pub path: Path, pub zone: u64, pub w: u64, pub now: u64, /// secret of the root commitment
    pub rs: Fr }
impl Spend {
    pub fn public(&self) -> Vec<Fr> {
        let nf = nullifier(self.sk, resv(self.sk, self.rid, self.zone, self.w), self.i);
        vec![hide(self.root, self.rs), nf, self.zone.into(), self.tag, value(weight(self.w, self.i), blind(self.sk, nf)), self.now.into()]
    }
}
impl ConstraintSynthesizer<Fr> for Spend {
    fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Res<()> {
        let p: Vec<V> = self.public().into_iter().map(|v| inp(&cs, v)).collect::<Res<_>>()?;
        let (root, s, path) = (self.root, self.rs, self.path.clone());
        self.body(&cs, &p, |leaf| root_var(&cs, leaf, &path)?.enforce_equal(&hidden_root(&cs, root, s, &p[0])?))
    }
}
impl Spend {
    /// The part independent of the list. `member` shows that the leaf was approved; only it looks at `p[0]`.
    pub fn body(self, cs: &ConstraintSystemRef<Fr>, p: &[V], member: impl FnOnce(&V) -> Res<()>) -> Res<()> {
        let (sk, rid) = (wit(cs, self.sk)?, wit(cs, self.rid)?);
        let w = wit(cs, self.w.into())?;
        let (unit, geo) = unpack(cs, self.w, &w, &age_var(cs, self.w, &p[5])?)?;
        let (mut i, mut val) = (V::zero(), unit);
        for k in 0..SLOTS.trailing_zeros() {
            let b = Boolean::new_witness(cs.clone(), || Ok((self.i >> k) & 1 == 1))?;
            let b = V::from(b);
            i += &b * Fr::from(1u64 << k);
            val *= b * &geo * Fr::from((1u64 << (1 << k)) - 1) + V::one(); // 2^(2^k) or 1
        }
        let r = hv(cs, 3, &[sk.clone(), rid, p[2].clone(), w.clone()])?;
        member(&r)?;
        // binds tag to the proof: equal to a value from the witness and squared (so the constraint is not empty)
        let t = wit(cs, self.tag)?;
        t.enforce_equal(&p[3])?;
        let _ = t.square()?;
        hv(cs, 4, &[sk.clone(), r, i])?.enforce_equal(&p[1])?;
        let s = hv(cs, 15, &[sk, p[1].clone()])?;
        hv(cs, 14, &[val, s])?.enforce_equal(&p[4])
    }
}

/// Public: commitment to the reservation root, zone, z_1..z_8. Each z is either the slot's nullifier or its padding; which one stays hidden.
#[derive(Clone)]
pub struct Burn { pub sk: Fr, pub rid: Fr, pub zone: u64, pub root: Fr, pub path: Path, pub real: [bool; SLOTS], pub w: u64, pub now: u64, /// secret of the root commitment
    pub rs: Fr }
impl Burn {
    pub fn public(&self) -> Vec<Fr> {
        let r = resv(self.sk, self.rid, self.zone, self.w);
        let mut v = vec![hide(self.root, self.rs), self.zone.into()];
        v.extend((0..SLOTS).map(|i| if self.real[i] { nullifier(self.sk, r, i) } else { dummy(self.sk, r, i) }));
        v.push(self.now.into());
        v
    }
}
impl ConstraintSynthesizer<Fr> for Burn {
    fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Res<()> {
        let p: Vec<V> = self.public().into_iter().map(|v| inp(&cs, v)).collect::<Res<_>>()?;
        let (root, path) = (hidden_root(&cs, self.root, self.rs, &p[0])?, self.path.clone());
        self.body(&cs, &p, |i, leaf, real| { let _ = i; root_var(&cs, leaf, &path)?.conditional_enforce_equal(&root, real) })
    }
}
impl Burn {
    /// The part independent of the list. `member(i, leaf, real?)`: if real, shows that the leaf was approved. Only the list path looks at the root commitment input.
    pub fn body(self, cs: &ConstraintSystemRef<Fr>, p: &[V], mut member: impl FnMut(usize, &V, &Boolean<Fr>) -> Res<()>) -> Res<()> {
        let sk = wit(cs, self.sk)?;
        let w = wit(cs, self.w.into())?;
        let _ = unpack(cs, self.w, &w, &age_var(cs, self.w, &p[2 + SLOTS])?)?; // only for range constraints
        let r = hv(cs, 3, &[sk.clone(), wit(cs, self.rid)?, p[1].clone(), w])?;
        member(0, &r, &Boolean::TRUE)?;
        for i in 0..SLOTS {
            let iv = V::constant(Fr::from(i as u64));
            let u = Boolean::new_witness(cs.clone(), || Ok(self.real[i]))?;
            let nf = hv(cs, 4, &[sk.clone(), r.clone(), iv.clone()])?;
            let d = hv(cs, 6, &[sk.clone(), r.clone(), iv])?;
            V::conditionally_select(&u, &nf, &d)?.enforce_equal(&p[2 + i])?;
        }
        Ok(())
    }
}

/// Closing evidence of the old reservation.
#[derive(Clone)]
pub enum Fin {
    /// Batch burn leaf: K refunded per real slot; nothing if spent (already 0 for K=1).
    Batch([bool; SLOTS], Path),
    /// (path, burned?) per slot: refund K if burned, K-1 if its spend is final, 0 without evidence.
    Slots(Vec<Option<(Path, bool)>>),
}
/// A single account step: optionally closes an old reservation and optionally opens a new one; whether either happened is hidden.
/// `live = false`: the closing is fake, refund 0, sigma fresh. `new_zone = 0`: the new leaf is padding (`filler`), locks 0, and can be neither spent nor closed.
/// Public: account, C0, C1, new leaf, sigma, reservation root, closing root, d = q-f, f. Zone sizes and the lock are hidden.
#[derive(Clone)]
pub struct Roll {
    pub sk: Fr, pub b: u64, pub r0: Fr, pub r1: Fr,
    pub new_rid: Fr, pub new_zone: u64, pub new_w: u64, pub new_k: u64, pub d: u64, pub f: u64,
    pub live: bool, pub rid: Fr, pub zone: u64, pub w: u64, pub k: u64, pub rroot: Fr, pub rpath: Path, pub root: Fr, pub fin: Fin,
    /// secrets of the root commitments
    pub rs: Fr, pub cs: Fr,
    /// epoch of the step; the new reservation is born no later than this epoch
    pub now: u64,
}
/// Makes a reservation closable once; it cannot be linked to R.
pub fn sigma(sk: Fr, r: Fr) -> Fr { h(5, &[sk, r]) }
/// List leaf that hides that no new reservation was opened; being in a separate domain (10) it is not a reservation for any (rid, Z).
pub fn filler(sk: Fr, rid: Fr) -> Fr { h(10, &[sk, rid]) }
impl Roll {
    pub fn lock(&self) -> u64 { if self.new_zone == 0 { 0 } else { self.new_k * total(self.new_w) } }
    pub fn leaf(&self) -> Fr { if self.new_zone == 0 { filler(self.sk, self.new_rid) } else { resv(self.sk, self.new_rid, self.new_zone, self.new_w) } }
    pub fn credit(&self) -> u64 {
        if !self.live { return 0; }
        (0..SLOTS).map(|i| weight(self.w, i) * match &self.fin {
            Fin::Batch(real, _) => self.k * real[i] as u64,
            Fin::Slots(v) => v[i].as_ref().map_or(0, |(_, b)| self.k - 1 + *b as u64),
        }).sum()
    }
    pub fn public(&self) -> Vec<Fr> {
        let nb = Fr::from(self.b) + Fr::from(self.credit()) - Fr::from(self.lock());
        vec![acct(self.sk), state(self.sk, self.b, self.r0), h(2, &[self.sk, nb, self.r1]), self.leaf(),
             sigma(self.sk, resv(self.sk, self.rid, self.zone, self.w)), hide(self.rroot, self.rs), hide(self.root, self.cs), self.d.into(), self.f.into(), self.now.into()]
    }
}
/// The root inside the commitment.
fn hidden_root(cs: &ConstraintSystemRef<Fr>, root: Fr, s: Fr, com: &V) -> Res<V> {
    let r = wit(cs, root)?;
    hv(cs, 20, &[r.clone(), wit(cs, s)?])?.enforce_equal(com)?;
    Ok(r)
}
/// Hidden zone mask and number of members.
fn mask_var(cs: &ConstraintSystemRef<Fr>, z: u64) -> Res<(V, V)> {
    let (mut zone, mut cnt) = (V::zero(), V::zero());
    for i in 0..64 {
        let v = V::from(Boolean::new_witness(cs.clone(), || Ok((z >> i) & 1 == 1))?);
        zone += &v * Fr::from(1u64 << i);
        cnt += v;
    }
    Ok((zone, cnt))
}
impl ConstraintSynthesizer<Fr> for Roll {
    fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Res<()> {
        let p: Vec<V> = self.public().into_iter().map(|v| inp(&cs, v)).collect::<Res<_>>()?;
        let (rroot, croot) = (hidden_root(&cs, self.rroot, self.rs, &p[5])?, hidden_root(&cs, self.root, self.cs, &p[6])?);
        let mut paths = vec![self.rpath.clone()];
        match &self.fin { Fin::Batch(_, x) => paths.push(x.clone()), Fin::Slots(v) => paths.extend(v.iter().map(|x| x.as_ref().map_or(Path::empty(), |x| x.0.clone()))) }
        self.body(&cs, &p, |i, leaf, real| root_var(&cs, leaf, &paths[i])?.conditional_enforce_equal(if i == 0 { &rroot } else { &croot }, real))
    }
}
impl Roll {
    /// The part independent of the list. `member(i, leaf, real?)`: if real, shows that the leaf was approved. Only the list path looks at the root commitment input.
    pub fn body(self, cs: &ConstraintSystemRef<Fr>, p: &[V], mut member: impl FnMut(usize, &V, &Boolean<Fr>) -> Res<()>) -> Res<()> {
        let (sk, b) = (wit(cs, self.sk)?, wit(cs, self.b.into())?);
        hv(cs, 1, std::slice::from_ref(&sk))?.enforce_equal(&p[0])?;
        hv(cs, 2, &[sk.clone(), b.clone(), wit(cs, self.r0)?])?.enforce_equal(&p[1])?;
        // new reservation
        let (zone, cnt) = mask_var(cs, self.new_zone)?;
        let (one, d, f) = (Fr::from(1u64), &p[7], &p[8]);
        let open = Boolean::new_witness(cs.clone(), || Ok(self.new_zone != 0))?;
        // 1 <= unit <= 2^40: the value is hidden, so allowing 0 would create rights for free
        let nw = wit(cs, self.new_w.into())?;
        // The birth may be earlier than `now`: an unfinished step is proven again in the next epoch with the same leaf. This only shortens its life.
        let (nu, ng) = unpack(cs, self.new_w, &nw, &age_var(cs, self.new_w, &p[9])?)?;
        small(cs, &(&nu - one), 40)?;
        let (rid, nk) = (wit(cs, self.new_rid)?, wit(cs, self.new_k.into())?);
        let real = hv(cs, 3, &[sk.clone(), rid.clone(), zone, nw.clone()])?;
        V::conditionally_select(&open, &real, &hv(cs, 10, &[sk.clone(), rid])?)?.enforce_equal(&p[3])?;
        // the lock cannot be too small: 1 <= K' <= 64 and K'*d + d - 1 >= s - f, i.e. K' >= max(1, floor((s-f)/d))
        small(cs, &(&nk - one), 6)?;
        small(cs, &(&nk * d + d - one + f - cnt), 14)?;
        let lock = V::from(open) * nk * nu * (ng * Fr::from((1u64 << SLOTS) - 1 - SLOTS as u64) + Fr::from(SLOTS as u64));
        // old reservation: K follows from the real size of the hidden zone
        let live = Boolean::new_witness(cs.clone(), || Ok(self.live))?;
        let (zone, cnt) = mask_var(cs, self.zone)?;
        // the refund cannot be too large: K = 1 or K*d <= s - f
        let (k, w) = (wit(cs, self.k.into())?, wit(cs, self.w.into())?);
        // Age is checked only for a real closing: a fake one gives no refund, but its sigma must stay the same when the epoch changes.
        let oldb = wit(cs, born(self.w).into())?;
        small(cs, &V::conditionally_select(&live, &(&p[9] - &oldb), &V::zero())?, 6)?;
        let (unit, geo) = unpack(cs, self.w, &w, &oldb)?;
        let mult = |i: usize| &geo * Fr::from((1u64 << i) - 1) + V::one();
        let is_one = Boolean::new_witness(cs.clone(), || Ok(self.k == 1))?;
        k.conditional_enforce_equal(&V::one(), &is_one)?;
        small(cs, &(&k - one), 6)?;
        small(cs, &V::conditionally_select(&is_one, &V::zero(), &(cnt - f - &k * d))?, 14)?;
        let r = hv(cs, 3, &[sk.clone(), wit(cs, self.rid)?, zone, w.clone()])?;
        member(0, &r, &live)?;
        hv(cs, 5, &[sk.clone(), r.clone()])?.enforce_equal(&p[4])?;
        let mut credit = V::zero();
        let idx = |i: usize| V::constant(Fr::from(i as u64));
        match &self.fin {
            Fin::Batch(real, _) => {
                let mut z = vec![];
                for i in 0..SLOTS {
                    let u = Boolean::new_witness(cs.clone(), || Ok(real[i]))?;
                    let nf = hv(cs, 4, &[sk.clone(), r.clone(), idx(i)])?;
                    let d = hv(cs, 6, &[sk.clone(), r.clone(), idx(i)])?;
                    z.push(V::conditionally_select(&u, &nf, &d)?);
                    credit += V::from(u) * &k * mult(i);
                }
                member(1, &hv(cs, 9, &z)?, &live)?;
            }
            Fin::Slots(v) => for i in 0..SLOTS {
                let f = Boolean::new_witness(cs.clone(), || Ok(v[i].is_some()))?;
                let burned = v[i].as_ref().is_some_and(|x| x.1);
                let u = V::from(Boolean::new_witness(cs.clone(), || Ok(burned))?);
                let nf = hv(cs, 4, &[sk.clone(), r.clone(), idx(i)])?;
                member(1 + i, &hv(cs, 8, &[nf, u.clone()])?, &f)?;
                credit += V::from(f) * (&k - one + u) * mult(i);
            },
        }
        let nb = b + V::from(live) * credit * unit - lock;
        range64(&nb)?;
        hv(cs, 2, &[sk, nb, wit(cs, self.r1)?])?.enforce_equal(&p[2])
    }
}

/// A received payment. Padding if there is no `path`.
#[derive(Clone)]
pub struct Note { pub nf: Fr, pub rho: Fr, /// amount and blinding of the note
    pub a: u64, pub t: Fr, pub path: Option<Path> }
impl Note {
    pub fn leaf(&self, sk: Fr) -> Fr { paid(self.nf, share(invoice(sk, self.rho), self.a, self.t)) }
}
/// The payer's proof: the slot value in V was split into two shares with nothing lost. The receiver learns neither the slot value nor the other share.
/// Public: share 1, share 2, V.
#[derive(Clone)]
pub struct Split { pub x: [Fr; 2], pub a: [u64; 2], pub t: [Fr; 2], pub s: Fr }
impl Split {
    pub fn public(&self) -> Vec<Fr> { vec![share(self.x[0], self.a[0], self.t[0]), share(self.x[1], self.a[1], self.t[1]), value(self.a[0] + self.a[1], self.s)] }
}
impl ConstraintSynthesizer<Fr> for Split {
    fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Res<()> {
        let p: Vec<V> = self.public().into_iter().map(|v| inp(&cs, v)).collect::<Res<_>>()?;
        let mut w = V::zero();
        for i in 0..2 {
            let a = wit(&cs, self.a[i].into())?;
            small(&cs, &a, 41)?; // a negative share would push the other above the slot value
            hv(&cs, 21, &[wit(&cs, self.x[i])?, a.clone(), wit(&cs, self.t[i])?])?.enforce_equal(&p[i])?;
            w += a;
        }
        hv(&cs, 14, &[w, wit(&cs, self.s)?])?.enforce_equal(&p[2])
    }
}
/// Adds at most CLAIMS payments to the account; how many are real is hidden. `open`: the account is opened by this step, its balance is 0 and `fee` is burned.
/// Public: account, C0 (0 when opening), C1, closing root, open, fee, omega_1..omega_8.
#[derive(Clone)]
pub struct Claim { pub sk: Fr, pub b: u64, pub r0: Fr, pub r1: Fr, pub open: bool, pub fee: u64, pub root: Fr, /// secret of the root commitment
    pub cs: Fr, pub pay: Vec<Note> }
impl Claim {
    pub fn credit(&self) -> u64 { self.pay.iter().filter(|p| p.path.is_some()).map(|p| p.a).sum() }
    pub fn public(&self) -> Vec<Fr> {
        let fee = if self.open { self.fee } else { 0 };
        let nb = Fr::from(self.b) + Fr::from(self.credit()) - Fr::from(fee);
        let mut v = vec![acct(self.sk), if self.open { Fr::zero() } else { state(self.sk, self.b, self.r0) }, h(2, &[self.sk, nb, self.r1]),
            hide(self.root, self.cs), self.open.into(), self.fee.into()];
        v.extend(self.pay.iter().map(|n| omega(self.sk, n.leaf(self.sk))));
        v
    }
}
impl ConstraintSynthesizer<Fr> for Claim {
    fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Res<()> {
        let p: Vec<V> = self.public().into_iter().map(|v| inp(&cs, v)).collect::<Res<_>>()?;
        let croot = hidden_root(&cs, self.root, self.cs, &p[3])?;
        let paths: Vec<_> = self.pay.iter().map(|n| n.path.clone().unwrap_or(Path::empty())).collect();
        self.body(&cs, &p, |i, leaf, real| root_var(&cs, leaf, &paths[i])?.conditional_enforce_equal(&croot, real))
    }
}
impl Claim {
    /// The part independent of the list. `member(i, leaf, real?)`: if real, shows that the leaf was approved. Only the list path looks at the root commitment input.
    pub fn body(self, cs: &ConstraintSystemRef<Fr>, p: &[V], mut member: impl FnMut(usize, &V, &Boolean<Fr>) -> Res<()>) -> Res<()> {
        let (sk, b) = (wit(cs, self.sk)?, wit(cs, self.b.into())?);
        hv(cs, 1, std::slice::from_ref(&sk))?.enforce_equal(&p[0])?;
        // open is a 0/1 value given by the relay: if 0 the old state is opened, if 1 the balance is zero
        let c0 = hv(cs, 2, &[sk.clone(), b.clone(), wit(cs, self.r0)?])?;
        ((c0 - &p[1]) * (V::one() - &p[4])).enforce_equal(&V::zero())?;
        (&b * &p[4]).enforce_equal(&V::zero())?;
        let mut nb = b - &p[4] * &p[5];
        for (i, n) in self.pay.iter().enumerate() {
            let real = Boolean::new_witness(cs.clone(), || Ok(n.path.is_some()))?;
            let (me, a) = (hv(cs, 12, &[sk.clone(), wit(cs, n.rho)?])?, wit(cs, n.a.into())?);
            // a < 2^41: a leaf enters the list only with a `Split` proof
            let leaf = hv(cs, 11, &[wit(cs, n.nf)?, hv(cs, 21, &[me, a.clone(), wit(cs, n.t)?])?])?;
            member(i, &leaf, &real)?;
            hv(cs, 13, &[sk.clone(), leaf])?.enforce_equal(&p[6 + i])?;
            nb += V::from(real) * a;
        }
        range64(&nb)?;
        hv(cs, 2, &[sk, nb, wit(cs, self.r1)?])?.enforce_equal(&p[2])
    }
}

/// Spends a received payment without collecting it. The zone was fixed with the request; the relay requires `K(Z) = 1`. The event is not in the proof.
/// Public: closing root, omega, zone, tag, value commitment. omega is the same as CLAIM's: only one of the two ways passes.
#[derive(Clone)]
pub struct Pass { pub sk: Fr, /// the note; its `rho` must be `zoned(base, zone)`
    pub note: Note, pub base: Fr, pub zone: u64, pub tag: Fr, pub root: Fr, pub path: Path, pub cs: Fr }
impl Pass {
    pub fn public(&self) -> Vec<Fr> {
        let o = omega(self.sk, self.note.leaf(self.sk));
        vec![hide(self.root, self.cs), o, self.zone.into(), self.tag, value(self.note.a, blind(self.sk, o))]
    }
}
impl ConstraintSynthesizer<Fr> for Pass {
    fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Res<()> {
        let p: Vec<V> = self.public().into_iter().map(|v| inp(&cs, v)).collect::<Res<_>>()?;
        let (root, s, path) = (self.root, self.cs, self.path.clone());
        self.body(&cs, &p, |leaf| root_var(&cs, leaf, &path)?.enforce_equal(&hidden_root(&cs, root, s, &p[0])?))
    }
}
impl Pass {
    /// The part independent of the list. `member` shows that the leaf was approved; only it looks at `p[0]`.
    pub fn body(self, cs: &ConstraintSystemRef<Fr>, p: &[V], member: impl FnOnce(&V) -> Res<()>) -> Res<()> {
        let (sk, a) = (wit(cs, self.sk)?, wit(cs, self.note.a.into())?);
        let rho = hv(cs, 23, &[wit(cs, self.base)?, p[2].clone()])?;
        let me = hv(cs, 12, &[sk.clone(), rho])?;
        // a < 2^41: a leaf enters the list only with a `Split` proof
        let leaf = hv(cs, 11, &[wit(cs, self.note.nf)?, hv(cs, 21, &[me, a.clone(), wit(cs, self.note.t)?])?])?;
        member(&leaf)?;
        hv(cs, 13, &[sk.clone(), leaf])?.enforce_equal(&p[1])?;
        let t = wit(cs, self.tag)?;
        t.enforce_equal(&p[3])?;
        let _ = t.square()?;
        let s = hv(cs, 15, &[sk, p[1].clone()])?;
        hv(cs, 14, &[a, s])?.enforce_equal(&p[4])
    }
}

/// The hidden root is in the current list of roots. Contains none of the account's secrets; a custodian can make it too. Public: root of roots, kind, commitment.
#[derive(Clone)]
pub struct Fresh { pub kind: u8, pub root: Fr, pub s: Fr, pub acc: Fr, pub path: Path }
impl Fresh { pub fn public(&self) -> Vec<Fr> { vec![self.acc, (self.kind as u64).into(), hide(self.root, self.s)] } }
impl ConstraintSynthesizer<Fr> for Fresh {
    fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Res<()> {
        let p: Vec<V> = self.public().into_iter().map(|v| inp(&cs, v)).collect::<Res<_>>()?;
        let r = hidden_root(&cs, self.root, self.s, &p[2])?;
        root_var(&cs, &hv(&cs, 19, &[p[1].clone(), r])?, &self.path)?.enforce_equal(&p[0])
    }
}

pub struct Keys { pub pk: ProvingKey<Bn254>, pub vk: PreparedVerifyingKey<Bn254> }
/// WARNING: setup with a fixed seed. Prototype only; anyone who knows the seed can forge proofs.
pub(crate) fn setup<C: ConstraintSynthesizer<Fr>>(c: C, seed: u64) -> Keys {
    let (pk, vk) = Groth16::<Bn254>::circuit_specific_setup(c, &mut StdRng::seed_from_u64(seed)).unwrap();
    Keys { pk, vk: prepare_verifying_key(&vk) }
}
pub fn k_spend() -> &'static Keys {
    static K: OnceLock<Keys> = OnceLock::new();
    let z = Fr::zero();
    K.get_or_init(|| setup(Spend { sk: z, rid: z, i: 0, tag: z, root: z, path: Path::empty(), zone: 0, w: 1, now: 0, rs: z }, 2))
}
pub fn k_burn() -> &'static Keys {
    static K: OnceLock<Keys> = OnceLock::new();
    let z = Fr::zero();
    K.get_or_init(|| setup(Burn { sk: z, rid: z, zone: 0, root: z, path: Path::empty(), real: [true; SLOTS], w: 1, now: 0, rs: z }, 4))
}
pub(crate) fn empty_roll(fin: Fin) -> Roll {
    let z = Fr::zero();
    Roll { sk: z, b: 0, r0: z, r1: z, new_rid: z, new_zone: 0, new_w: 1, new_k: 1, d: 1, f: 0, live: false, rid: z, zone: 0, w: 1, k: 1, rroot: z, rpath: Path::empty(), root: z, fin, rs: z, cs: z, now: 0 }
}
pub fn k_roll_slots() -> &'static Keys {
    static K: OnceLock<Keys> = OnceLock::new();
    K.get_or_init(|| setup(empty_roll(Fin::Slots(vec![None; SLOTS])), 3))
}
pub fn k_roll_batch() -> &'static Keys {
    static K: OnceLock<Keys> = OnceLock::new();
    K.get_or_init(|| setup(empty_roll(Fin::Batch([false; SLOTS], Path::empty())), 5))
}
pub fn k_split() -> &'static Keys {
    static K: OnceLock<Keys> = OnceLock::new();
    let z = Fr::zero();
    K.get_or_init(|| setup(Split { x: [z; 2], a: [0; 2], t: [z; 2], s: z }, 8))
}
pub fn k_fresh() -> &'static Keys {
    static K: OnceLock<Keys> = OnceLock::new();
    let z = Fr::zero();
    K.get_or_init(|| setup(Fresh { kind: 0, root: z, s: z, acc: z, path: Path::empty() }, 7))
}
pub fn k_claim() -> &'static Keys {
    static K: OnceLock<Keys> = OnceLock::new();
    let z = Fr::zero();
    K.get_or_init(|| setup(Claim { sk: z, b: 0, r0: z, r1: z, open: false, fee: 0, root: z, cs: z, pay: vec![Note { nf: z, rho: z, a: 0, t: z, path: None }; CLAIMS] }, 6))
}
pub fn k_pass() -> &'static Keys {
    static K: OnceLock<Keys> = OnceLock::new();
    let z = Fr::zero();
    K.get_or_init(|| setup(Pass { sk: z, note: Note { nf: z, rho: zoned(z, 0), a: 0, t: z, path: None }, base: z, zone: 0, tag: z, root: z, path: Path::empty(), cs: z }, 9))
}
pub fn prove<C: ConstraintSynthesizer<Fr>>(k: &Keys, c: C) -> Vec<u8> {
    let p = Groth16::<Bn254>::prove(&k.pk, c, &mut rand::rngs::OsRng).unwrap();
    let mut o = vec![];
    p.serialize_compressed(&mut o).unwrap();
    o
}
/// Size of a proof; the decoder would silently ignore the excess, and appended garbage would be stored and passed on with the certificate.
pub const PROOF: usize = 128;
pub fn verify(k: &Keys, public: &[Fr], proof: &[u8]) -> bool {
    if proof.len() != PROOF { return false; }
    let Ok(p) = Proof::<Bn254>::deserialize_compressed(proof) else { return false };
    Groth16::<Bn254>::verify_with_processed_vk(&k.vk, public, &p).unwrap_or(false)
}
/// Root of the empty list; needed on every request, 14 hashes.
pub fn empty_root() -> Fr { static R: OnceLock<Fr> = OnceLock::new(); *R.get_or_init(|| Frontier::new().root()) }
pub fn to_field(b: &[u8]) -> Fr { use sha2::Digest; Fr::from_le_bytes_mod_order(&sha2::Sha256::digest(b)) }
