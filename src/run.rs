//! General ZK programs. A program is a Groth16 circuit written by anyone; its address is the hash of its verification key (`zkp://net/<hash>`).
//! The relay does not know what the circuit proves. Public inputs always have the same layout: `[until, nul_1..nul_a, data_1..data_b]`.
//! The promise: for a result with `n-f` signatures the proof is valid, and no other result with the same `(program, until, nul)` can be approved (Theorem 5).
//! Putting the context (poll, group root, message) into `data` and binding `nul` to it is the job of whoever writes the circuit.
use crate::{client::{collect, Fail, Net}, relay::{num, Params}, seal::{self, Pt}, wire::*, zk};
use ark_bn254::{Bn254, Fr};
use ark_ff::PrimeField;
use ark_groth16::{prepare_verifying_key, Groth16, VerifyingKey};
use ark_relations::r1cs::ConstraintSynthesizer;
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_snark::SNARK;
use sha2::{Digest, Sha256};

pub const MAX_VK: usize = 4096;
pub const MAX_NUL: usize = 8;
pub const MAX_DATA: usize = 32;
/// The `until` of a result may be at most this many epochs ahead; marks are kept until then.
pub const MAX_AHEAD: u64 = zk::LIFE;

/// Keys held by the circuit's author. Whoever ran the setup (or knows its randomness) can forge proofs for this program; other programs are unaffected.
pub struct Program { pub keys: zk::Keys, pub vk: Vec<u8> }
impl Program {
    pub fn new<C: ConstraintSynthesizer<Fr>>(empty: C) -> Self {
        let (pk, vk) = Groth16::<Bn254>::circuit_specific_setup(empty, &mut rand::rngs::OsRng).unwrap();
        let mut b = vec![];
        vk.serialize_compressed(&mut b).unwrap();
        Program { keys: zk::Keys { pk, vk: prepare_verifying_key(&vk) }, vk: b }
    }
    pub fn id(&self) -> String { id(&self.vk) }
}
pub fn id(vk: &[u8]) -> String { hex(&Sha256::digest(vk)) }

/// Verification with a foreign key. A damaged key or a wrong number of inputs only yields `false`.
pub fn verify(vk: &[u8], pubs: &[Fr], proof: &[u8]) -> bool {
    // The size is known in advance. The decoder trusts the length field inside and allocates that much memory: a made-up number would crash the relay.
    let (n, fixed) = (pubs.len() + 1, 32 + 3 * 64);
    if proof.len() != zk::PROOF || vk.len() != fixed + 8 + 32 * n || vk[fixed..fixed + 8] != (n as u64).to_le_bytes() { return false; }
    let Ok(vk) = VerifyingKey::<Bn254>::deserialize_compressed(vk) else { return false };
    let vk = prepare_verifying_key(&vk);
    let Ok(p) = ark_groth16::Proof::<Bn254>::deserialize_compressed(proof) else { return false };
    Groth16::<Bn254>::verify_with_processed_vk(&vk, pubs, &p).unwrap_or(false)
}

/// The result a program claims.
#[derive(Clone, Debug, PartialEq)]
pub struct Claimed { pub program: String, pub until: u64, pub nul: Vec<Fr>, pub data: Vec<Fr>, /** single spend shared by all programs: empty or `[last week, x1, y1, ..]` */ pub once: Vec<Fr> }
impl Claimed {
    pub fn parse(m: &Msg, program: String) -> Result<Self, String> {
        let c = Claimed { program, until: num(m, "until")?, nul: m.frs("nul")?, data: m.frs("data")?, once: if m.get("once").is_ok() { m.frs("once")? } else { vec![] } };
        if m.get("once").is_ok() && c.spends().is_none() { return Err("400 BAD once".into()); }
        if c.nul.len() > MAX_NUL || c.data.len() > MAX_DATA { return Err("400 TOO_MANY_INPUTS".into()); }
        if (1..c.nul.len()).any(|i| c.nul[..i].contains(&c.nul[i])) { return Err("400 REPEATED_NUL".into()); }
        Ok(c)
    }
    pub fn public(&self) -> Vec<Fr> { [&[Fr::from(self.until)], &self.nul[..], &self.once[..], &self.data[..]].concat() }
    /// Last week and keys of the spent notes; `None` if the layout or a point is damaged.
    pub fn spends(&self) -> Option<(u64, Vec<Pt>)> {
        let n = self.once.len();
        if n < 3 || n.is_multiple_of(2) || n > 2 * MAX_NUL + 1 { return None; }
        let e = self.once[0].into_bigint().0;
        if e[1..] != [0; 3] { return None; }
        let p = self.once[1..].chunks(2).map(|p| seal::spend_read(p[0], p[1])).collect::<Option<Vec<_>>>()?;
        (1..p.len()).all(|i| !p[..i].contains(&p[i])).then_some((e[0], p))
    }
    /// Names of the notes at the relay; the program is not included, so a note is spent once across all programs.
    pub fn once_marks(&self) -> Vec<[u8; 32]> { self.once.get(1..).unwrap_or(&[]).chunks(2).map(|p| Sha256::digest(format!("once|{}|{}", fr(self.once[0]), frs(p))).into()).collect() }
    /// Did the owner of every note key sign this result? Without the signature, a malicious relay seeing the request could spend the note first with a made-up program.
    pub fn owned(&self, own: &str) -> bool {
        let (Some((_, p)), v) = (self.spends(), own.split(',').collect::<Vec<_>>()) else { return false };
        v.len() == p.len() && p.iter().zip(v).all(|(p, s)| unhex(s).is_some_and(|s| seal::owned(p, &self.stmt(), &s)))
    }
    /// Fee charged while the mark space is full: `fee` per mark
    pub fn price(&self, p: &Params) -> u64 { p.fee * (self.nul.len() + self.once.get(1..).map_or(0, |o| o.len() / 2)) as u64 }
    /// The invoice the fee is paid to. It is a hash: no opening of the form `H(12, sk, rho)` is known, so nobody can collect it and the fee is burned.
    /// Bound to the whole result: a payment cannot carry another result.
    pub fn fee_bill(&self) -> Fr { zk::to_field(format!("zkp-run-fee-v1|{}", self.stmt()).as_bytes()) }
    /// Fields of the result in the message
    pub fn put(&self, m: Msg) -> Msg {
        let m = m.with("until", self.until.to_string()).with("nul", frs(&self.nul)).with("data", frs(&self.data));
        if self.once.is_empty() { m } else { m.with("once", frs(&self.once)) }
    }
    /// The text the relay signs; the whole result is inside it.
    pub fn stmt(&self) -> String { format!("zkp-v0|RUN|{}|{}|{}|{}{}", self.program, self.until, frs(&self.nul), frs(&self.data), if self.once.is_empty() { String::new() } else { format!("|once|{}", frs(&self.once)) }) }
    /// Names of the marks at the relay. Program and `until` are included: programs cannot fill up each other's marks.
    pub fn marks(&self) -> Vec<[u8; 32]> { self.nul.iter().map(|n| Sha256::digest(format!("{}|{}|{}", self.program, self.until, fr(*n))).into()).collect() }
}

/// Submits the result to all relays. No account, collateral or list needed. Returns a certificate anyone can check with the relay keys alone.
pub fn run(net: &dyn Net, p: &Params, vk: &[u8], proof: &[u8], until: u64, nul: &[Fr], data: &[Fr]) -> Result<Msg, Fail> { run_with(net, p, vk, proof, until, nul, data, &[], &[]) }
/// `more`: fields added to the request that are not part of the signed result (permission to open a job, seal proof).
pub fn run_with(net: &dyn Net, p: &Params, vk: &[u8], proof: &[u8], until: u64, nul: &[Fr], data: &[Fr], once: &[Fr], more: &[(&str, &str)]) -> Result<Msg, Fail> {
    let c = Claimed { program: id(vk), until, nul: nul.to_vec(), data: data.to_vec(), once: once.to_vec() };
    let m = c.put(Msg::new(&format!("RUN zkp://net/{}", c.program))).with("vk", hex(vk)).with("proof", hex(proof));
    let m = more.iter().fold(m, |m, (k, v)| m.with(k, *v));
    let (ok, bad) = collect(net, p, &(0..p.n).collect::<Vec<_>>(), &m, &c.stmt());
    if ok.len() < p.strong() { return Err(Fail(bad)); }
    let cert = ok.iter().map(|(i, s)| format!("{i}={s}")).collect::<Vec<_>>().join(",");
    Ok(c.put(Msg::new("RESULT zkp://net/run")).with("program", &c.program).with("cert", cert))
}
/// Fee field from a `Client::pay` certificate: the payment certificate and the opening of the paid share (not of the change).
pub fn fee_text(slip: &Msg) -> Result<String, String> {
    let mut m = Msg::new("FEE");
    for k in ["nf", "l1", "l2", "vc", "split", "zone", "cert", "blind"] { m = m.with(k, slip.get(k)?); }
    Ok(hex(m.encode().as_bytes()))
}
/// Checks the certificate and returns the result inside. The caller **must check** that `program`, `until` and the context in `data` are the expected ones.
pub fn check(p: &Params, m: &Msg) -> Result<Claimed, String> {
    let c = Claimed::parse(m, m.get("program")?.into())?;
    if !p.cert_ok(&c.stmt(), m.get("cert")?, p.strong(), p.all()) { return Err("403 BAD_CERT".into()); }
    Ok(c)
}
