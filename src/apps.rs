//! Two non-payment example circuits for `RUN`. They are not part of the protocol: relays know nothing about them, and anyone writes their own circuit the same way.
//! Hash domains start at 1000 so they never collide with the protocol's own domains.
use crate::zk::{h, hv, inp, root_var, small, wit, Path, Res, V};
use ark_bn254::Fr;
use ark_ff::Zero;
use ark_r1cs_std::{eq::EqGadget, fields::FieldVar};
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystemRef};

pub fn member(sk: Fr) -> Fr { h(1000, &[sk]) }
pub fn ballot(sk: Fr, poll: Fr, until: u64) -> Fr { h(1001, &[sk, poll, until.into()]) }
/// Someone on the membership list votes once in `poll` for a public option; who they are stays hidden.
/// Public: until, ballot, group root, poll, option.
#[derive(Clone)]
pub struct Vote { pub sk: Fr, pub path: Path, pub root: Fr, pub poll: Fr, pub until: u64, pub choice: Fr }
impl Vote {
    pub fn empty() -> Self { let z = Fr::zero(); Vote { sk: z, path: Path::empty(), root: z, poll: z, until: 0, choice: z } }
    pub fn nul(&self) -> Vec<Fr> { vec![ballot(self.sk, self.poll, self.until)] }
    pub fn data(&self) -> Vec<Fr> { vec![self.root, self.poll, self.choice] }
}
impl ConstraintSynthesizer<Fr> for Vote {
    fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Res<()> {
        let p: Vec<V> = [vec![self.until.into()], self.nul(), self.data()].concat().into_iter().map(|v| inp(&cs, v)).collect::<Res<_>>()?;
        let sk = wit(&cs, self.sk)?;
        root_var(&cs, &hv(&cs, 1000, std::slice::from_ref(&sk))?, &self.path)?.enforce_equal(&p[2])?;
        hv(&cs, 1001, &[sk, p[3].clone(), p[0].clone()])?.enforce_equal(&p[1])?;
        bind(&cs, self.choice, &p[4])
    }
}

/// The leaf the issuer puts on its list. The issuer knows only the public member number (`member`) and the year it checked itself, never the secret.
pub fn card(member: Fr, born: u64) -> Fr { h(1002, &[member, born.into()]) }
/// "I am on the issuer's list and was born in `limit` at the latest." Year and person stay hidden. There is no mark; `ask` is a one-time number given by the verifier.
/// Public: until, issuer root, limit, ask.
#[derive(Clone)]
pub struct Age { pub sk: Fr, pub born: u64, pub path: Path, pub root: Fr, pub limit: u64, pub ask: Fr, pub until: u64 }
impl Age {
    pub fn empty() -> Self { let z = Fr::zero(); Age { sk: z, born: 0, path: Path::empty(), root: z, limit: 0, ask: z, until: 0 } }
    pub fn data(&self) -> Vec<Fr> { vec![self.root, self.limit.into(), self.ask] }
}
impl ConstraintSynthesizer<Fr> for Age {
    fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Res<()> {
        let p: Vec<V> = [vec![self.until.into()], self.data()].concat().into_iter().map(|v| inp(&cs, v)).collect::<Res<_>>()?;
        let (sk, born) = (wit(&cs, self.sk)?, wit(&cs, self.born.into())?);
        root_var(&cs, &hv(&cs, 1002, &[hv(&cs, 1000, &[sk])?, born.clone()])?, &self.path)?.enforce_equal(&p[1])?;
        small(&cs, &born, 16)?;
        small(&cs, &(&p[2] - born), 16)?; // limit - born >= 0
        bind(&cs, self.until.into(), &p[0])?;
        bind(&cs, self.ask, &p[3])
    }
}
/// Binds a public input that is not used elsewhere in the circuit to the proof.
fn bind(cs: &ConstraintSystemRef<Fr>, v: Fr, p: &V) -> Res<()> {
    let w = wit(cs, v)?;
    w.enforce_equal(p)?;
    w.square().map(|_| ())
}
