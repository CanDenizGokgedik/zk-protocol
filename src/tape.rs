//! Side file that speeds up startup: the results of the Poseidon hashes taken while replaying the log, in the order they were taken.
//! It is only a cache. Spends, accounts and votes are always read from the real log; only tree hashes come from this file.
//! A single SHA-256 in the file covers all inputs and results in order: a deleted, damaged, old or foreign file is dropped and the log is replayed without it.
use crate::zk;
use ark_bn254::Fr;
use ark_ff::{BigInteger, PrimeField};
use ark_serialize::CanonicalDeserialize;
use sha2::{Digest, Sha256};
use std::{io::Write, path::{Path, PathBuf}};

/// If the definition of the hash changes, this must change too.
const MAGIC: &[u8; 16] = b"zkp-tape-v1\0\0\0\0\0";
/// The file is not rewritten until this many new hashes accumulate.
pub const FEW: usize = 1024;
/// One in this many results from the file is recomputed and compared.
const PROBE: usize = 64;

pub struct Tape { out: Vec<u8>, /** number of results from the file, and their hash */ n: usize, want: [u8; 32], at: usize, sum: Sha256, bad: bool, skew: usize }
impl Tape {
    pub fn empty() -> Self { Tape { out: vec![], n: 0, want: [0; 32], at: 0, sum: Sha256::new(), bad: false, skew: rand::random::<usize>() % PROBE } }
    pub fn file(log: &Path) -> PathBuf { let mut s = log.as_os_str().to_owned(); s.push(".tape"); s.into() }
    pub fn load(log: &Path) -> Option<Self> {
        let mut v = std::fs::read(Self::file(log)).ok()?;
        if v.len() <= 48 || v.len() % 32 != 16 || &v[..16] != MAGIC { return None; }
        let want = v[16..48].try_into().unwrap();
        v.drain(..48);
        Some(Tape { n: v.len() / 32, out: v, want, ..Tape::empty() })
    }
    pub fn h(&mut self, dom: u64, xs: &[Fr]) -> Fr {
        self.sum.update(dom.to_le_bytes());
        for x in xs { self.sum.update(x.into_bigint().to_bytes_le()); }
        let i = self.at;
        self.at += 1;
        if i >= self.n || self.bad {
            let y = zk::h(dom, xs);
            let b = y.into_bigint().to_bytes_le();
            self.sum.update(&b);
            self.out.extend(b);
            return y;
        }
        let b = &self.out[32 * i..32 * i + 32];
        self.sum.update(b);
        let y = Fr::deserialize_compressed(b).ok().filter(|y| i % PROBE != self.skew || *y == zk::h(dom, xs));
        self.bad = y.is_none() || i + 1 == self.n && self.sum.clone().finalize()[..] != self.want;
        y.unwrap_or_default()
    }
    /// Number of results that came from the file
    pub fn reused(&self) -> usize { self.n }
    /// Was every result from the file used and verified? If not, the state built must be dropped.
    pub fn sound(&self) -> bool { !self.bad && self.at >= self.n }
    /// If it cannot be written, only the next startup is slow; so no error is reported and the disk is not waited for.
    pub fn save(self, log: &Path) {
        if self.at < self.n + FEW { return; }
        let (to, sum) = (Self::file(log), self.sum.finalize());
        let mut tmp = to.clone().into_os_string();
        tmp.push(".tmp");
        let put = || { let mut f = std::fs::File::create(&tmp)?; f.write_all(MAGIC)?; f.write_all(&sum)?; f.write_all(&self.out)?; drop(f); std::fs::rename(&tmp, &to) };
        if put().is_err() { let _ = std::fs::remove_file(&tmp); }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    /// Hashes with the same order and inputs come out right from the file; the slightest deviation invalidates the whole file.
    #[test]
    fn a_tape_is_all_or_nothing() {
        let log = std::env::temp_dir().join(format!("zkp-tape-{}", std::process::id()));
        let run = |mut t: Tape, n: u64, odd: u64| { let v: Vec<_> = (0..n).map(|i| t.h(7, &[Fr::from(i + (i == odd) as u64 * 1_000_000), Fr::from(5u64)])).collect(); (t, v) };
        let n = 1500u64;
        let no = u64::MAX;
        let (t, real) = run(Tape::empty(), n, no);
        t.save(&log);
        let load = || Tape::load(&log).unwrap();
        let (t, v) = run(load(), n, no);
        assert!(t.sound() && t.reused() == 1500 && v == real);
        assert!(run(load(), n + 10, no).0.sound()); // the log grew
        assert!(!run(load(), n - 1, no).0.sound()); // the log is shorter
        for odd in [0, 700, n - 1] { assert!(!run(load(), n, odd).0.sound(), "{odd}"); } // another log
        let good = std::fs::read(Tape::file(&log)).unwrap();
        // a file with every result wrong but consistent with itself (as with an old definition of the hash): recomputation catches it
        let (mut sum, mut out) = (Sha256::new(), vec![]);
        for i in 0..n {
            sum.update(7u64.to_le_bytes());
            for x in [Fr::from(i), Fr::from(5u64)] { sum.update(x.into_bigint().to_bytes_le()); }
            let b = Fr::from(i + 9).into_bigint().to_bytes_le();
            sum.update(&b);
            out.extend(b);
        }
        std::fs::write(Tape::file(&log), [&MAGIC[..], &sum.finalize(), &out].concat()).unwrap();
        assert!(!run(load(), n, no).0.sound());
        for at in [0, 16, 48, 48 + 31, 5000, good.len() - 1] { // a single byte; 48 + 31: the number may fall outside the field
            let mut b = good.clone();
            b[at] ^= 0x80;
            std::fs::write(Tape::file(&log), b).unwrap();
            assert!(Tape::load(&log).map_or(true, |t| !run(t, n, no).0.sound()), "{at}");
        }
        for len in [0, 10, 48, 49, 80, good.len() - 32, good.len() - 1] {
            std::fs::write(Tape::file(&log), &good[..len]).unwrap();
            assert!(Tape::load(&log).map_or(true, |t| !run(t, n, no).0.sound()), "{len}");
        }
        std::fs::remove_file(Tape::file(&log)).unwrap();
    }
}
