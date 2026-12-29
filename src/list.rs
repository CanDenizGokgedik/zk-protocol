//! The issuer's signed member list. A removed member's leaf becomes 0; places do not shift, the version goes up.
use crate::{wire::*, zk};
use ark_bn254::Fr;
use ark_ff::Zero;
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};

#[derive(Clone, Debug, PartialEq)]
pub struct List { pub issuer: [u8; 32], pub version: u64, pub leaves: Vec<Fr>, sig: [u8; 64] }
fn stmt(version: u64, leaves: &[Fr]) -> Vec<u8> { [&b"zkp-list-v1|"[..], &version.to_be_bytes(), &pack(leaves)].concat() }
fn pack(l: &[Fr]) -> Vec<u8> { l.iter().flat_map(|x| unhex(&fr(*x)).unwrap()).collect() }
impl List {
    pub fn sign(key: &[u8; 32], version: u64, leaves: Vec<Fr>) -> List {
        assert!(leaves.len() <= 1 << zk::DEPTH);
        let k = SigningKey::from_bytes(key);
        List { issuer: k.verifying_key().to_bytes(), version, sig: k.sign(&stmt(version, &leaves)).to_bytes(), leaves }
    }
    pub fn bytes(&self) -> Vec<u8> { [&self.issuer[..], &self.version.to_be_bytes(), &self.sig, &pack(&self.leaves)].concat() }
    /// None if the signature does not match.
    pub fn read(b: &[u8]) -> Option<List> {
        if b.len() < 104 || !(b.len() - 104).is_multiple_of(32) || b.len() > 104 + (32 << zk::DEPTH) { return None; }
        let (issuer, version, sig) = (b[..32].try_into().ok()?, u64::from_be_bytes(b[32..40].try_into().ok()?), b[40..104].try_into().ok()?);
        let leaves: Vec<Fr> = b[104..].chunks(32).map(|c| unfr(&hex(c))).collect::<Option<_>>()?;
        VerifyingKey::from_bytes(&issuer).ok()?.verify_strict(&stmt(version, &leaves), &Signature::from_bytes(&sig)).ok()?;
        Some(List { issuer, version, leaves, sig })
    }
    /// File format: the first line is issuer, version and signature; then one leaf per line.
    pub fn text(&self) -> String { format!("zkp-list-v1 {} {} {}\n", hex(&self.issuer), self.version, hex(&self.sig)) + &self.leaves.iter().map(|l| fr(*l) + "\n").collect::<String>() }
    pub fn parse(s: &str) -> Option<List> {
        let (a, b) = s.split_once('\n')?;
        let [_, k, v, sig] = a.split(' ').collect::<Vec<_>>()[..] else { return None };
        if !a.starts_with("zkp-list-v1 ") { return None; }
        Self::read(&[unhex(k)?, v.parse::<u64>().ok()?.to_be_bytes().to_vec(), unhex(sig)?, b.lines().map(unhex).collect::<Option<Vec<_>>>()?.concat()].concat())
    }
    pub fn alive(&self) -> usize { self.leaves.iter().filter(|l| !l.is_zero()).count() }
    /// May it replace the current one: same issuer, not older, and the same list if the version is the same.
    pub fn follows(&self, old: &List) -> bool { self.issuer == old.issuer && (self.version > old.version || self == old) }
}
