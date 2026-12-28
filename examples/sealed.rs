//! The cost of membership without a list: the two proofs used before (`Spend` or `Pass`, then `Fresh`) against the single proof that verifies the signature inside. No network or disk.
use ark_bn254::Fr;
use ark_ff::{UniformRand, Zero};
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystem};
use std::time::Instant;
use zkproto::{attest::*, zk::{self, *}};
fn rnd() -> Fr { Fr::rand(&mut rand::rngs::OsRng) }
fn size(c: impl ConstraintSynthesizer<Fr>) -> usize { let cs = ConstraintSystem::<Fr>::new_ref(); c.generate_constraints(cs.clone()).unwrap(); assert!(cs.is_satisfied().unwrap()); cs.num_constraints() }
/// Medians; the variants take turns so that other work on the machine favours neither.
fn race(rounds: usize, fs: &mut [(&str, usize, Box<dyn FnMut() + '_>)]) {
    let mut t = vec![vec![]; fs.len()];
    for r in 0..=rounds { for (k, f) in fs.iter_mut().enumerate() { let s = Instant::now(); f.2(); if r > 0 { t[k].push(s.elapsed().as_secs_f64() * 1e3); } } }
    for (f, mut v) in fs.iter().zip(t) { v.sort_by(f64::total_cmp); println!("{:<44}{:>8} {:>9.2} ms [{:.2}, {:.2}]", f.0, if f.1 > 0 { f.1.to_string() } else { String::new() }, v[v.len() / 2], v[0], v[v.len() - 1]); }
}
fn main() {
    let ks: Vec<_> = (0..12).map(|i| Key::new(&[i])).collect();
    let ring = Ring::new(ks.iter().map(|k| k.a).collect(), 2).unwrap();
    let seal = |m: Fr| {
        let n = [ks[0].nonce(), ks[1].nonce()];
        let s = Session::new(vec![(0, ks[0].a, n[0].1), (1, ks[1].a, n[1].1)], m);
        let p = [(0, ks[0].sign(n[0].0, &ring, 3, &s.r, m).unwrap()), (1, ks[1].sign(n[1].0, &ring, 3, &s.r, m).unwrap())];
        s.finish(&p).unwrap()
    };
    let (sk, rid, z) = (rnd(), rnd(), 0b1111);
    let r = resv(sk, rid, z, 5);
    let (root, path) = zk::tree(&[rnd(), r, rnd()], Some(1));
    let s = Spend { sk, rid, i: 2, tag: rnd(), root, path, zone: z, w: 5, now: 0, rs: rnd() };
    let base = rnd();
    let mut note = Note { nf: rnd(), rho: zoned(base, z), a: 9, t: rnd(), path: None };
    let leaf = note.leaf(sk);
    let (root, path) = zk::tree(&[leaf], Some(0));
    note.path = None;
    let ps = Pass { sk, note, base, zone: z, tag: rnd(), root, path, cs: rnd() };
    let (acc, path) = zk::tree(&[anchor(1, root)], Some(0));
    let fr = Fresh { kind: 1, root, s: rnd(), acc, path };
    let sx = SpendSealed { s: s.clone(), seal: seal(message(LOCKED, r)), ring: ring.clone() };
    let px = PassSealed { s: ps.clone(), seal: seal(message(NOTE, leaf)), ring: ring.clone() };
    for k in [zk::k_spend(), zk::k_pass(), zk::k_fresh(), k_spend_sealed(), k_pass_sealed()] { std::hint::black_box(&k.pk); }
    println!("{:<44}{:>8}   median [min, max]", "PROOF", "constraints");
    race(15, &mut [
        ("SPEND, with a list", size(s.clone()), Box::new(|| { prove(zk::k_spend(), s.clone()); })),
        ("PASS, with a list", size(ps.clone()), Box::new(|| { prove(zk::k_pass(), ps.clone()); })),
        ("  root refresh added to both", size(fr.clone()), Box::new(|| { prove(zk::k_fresh(), fr.clone()); })),
        ("SPEND, signature inside", size(sx.clone()), Box::new(|| { prove(k_spend_sealed(), sx.clone()); })),
        ("PASS, signature inside", size(px.clone()), Box::new(|| { prove(k_pass_sealed(), px.clone()); })),
    ]);
    // account steps: all full, i.e. eight real payments, eight real closings
    let nfs: Vec<_> = (0..8).map(|i| nullifier(sk, r, i)).collect();
    let (rroot, rpath) = zk::tree(&[r], Some(0));
    let bl = batch(&nfs);
    let ends: Vec<_> = nfs.iter().map(|n| closed(*n, true)).collect();
    let burn = Burn { sk, rid, zone: z, root: rroot, path: rpath.clone(), real: [true; 8], w: 5, now: 0, rs: rnd() };
    let rb = Roll { sk, b: 100, r0: rnd(), r1: rnd(), new_rid: rnd(), new_zone: z, new_w: 1, new_k: 1, d: 2, f: 1, live: true, rid, zone: z, w: 5, k: 1, rroot, rpath, root: zk::tree(&[bl], None).0, fin: Fin::Batch([true; 8], zk::tree(&[bl], Some(0)).1), rs: rnd(), cs: rnd(), now: 0 };
    let rs = Roll { root: zk::tree(&ends, None).0, fin: Fin::Slots((0..8).map(|i| Some((zk::tree(&ends, Some(i)).1, true))).collect()), ..rb.clone() };
    let mut pay: Vec<_> = (0..8).map(|i| Note { nf: rnd(), rho: rnd(), a: 7 + i, t: rnd(), path: None }).collect();
    let ls: Vec<_> = pay.iter().map(|n| n.leaf(sk)).collect();
    for (i, n) in pay.iter_mut().enumerate() { n.path = Some(zk::tree(&ls, Some(i)).1); }
    let cl = Claim { sk, b: 1, r0: rnd(), r1: rnd(), open: false, fee: 4, root: zk::tree(&ls, None).0, cs: rnd(), pay };
    let note = |l: &Fr| seal(message(NOTE, *l));
    let own = seal(message(LOCKED, r));
    let xb = BurnSealed { s: burn.clone(), seals: vec![own.clone()], ring: ring.clone() };
    let xrb = RollSealed { s: rb.clone(), seals: vec![own.clone(), note(&bl)], ring: ring.clone() };
    let xrs = RollSealed { s: rs.clone(), seals: std::iter::once(own).chain(ends.iter().map(note)).collect(), ring: ring.clone() };
    let xc = ClaimSealed { s: cl.clone(), seals: ls.iter().map(note).collect(), ring: ring.clone() };
    for k in [zk::k_burn(), zk::k_roll_batch(), zk::k_roll_slots(), zk::k_claim(), k_burn_sealed(), k_roll_batch_sealed(), k_roll_slots_sealed(), k_claim_sealed()] { std::hint::black_box(&k.pk); }
    println!("ACCOUNT STEPS (those with a list also need root refreshes: BURN and CLAIM 1, ROLL 2)");
    race(9, &mut [
        ("BURN, with a list", size(burn.clone()), Box::new(|| { prove(zk::k_burn(), burn.clone()); })),
        ("BURN, signature inside", size(xb.clone()), Box::new(|| { prove(k_burn_sealed(), xb.clone()); })),
        ("ROLL batch, with a list", size(rb.clone()), Box::new(|| { prove(zk::k_roll_batch(), rb.clone()); })),
        ("ROLL batch, signature inside", size(xrb.clone()), Box::new(|| { prove(k_roll_batch_sealed(), xrb.clone()); })),
        ("ROLL slots, with a list", size(rs.clone()), Box::new(|| { prove(zk::k_roll_slots(), rs.clone()); })),
        ("ROLL slots, signature inside", size(xrs.clone()), Box::new(|| { prove(k_roll_slots_sealed(), xrs.clone()); })),
        ("CLAIM, with a list", size(cl.clone()), Box::new(|| { prove(zk::k_claim(), cl.clone()); })),
        ("CLAIM, signature inside", size(xc.clone()), Box::new(|| { prove(k_claim_sealed(), xc.clone()); })),
        ("root refresh", size(fr.clone()), Box::new(|| { prove(zk::k_fresh(), fr.clone()); })),
    ]);
    let (a, b, f) = (prove(zk::k_spend(), s.clone()), prove(k_spend_sealed(), sx.clone()), prove(zk::k_fresh(), fr.clone()));
    let c = Checker::new(k_spend_sealed(), &ring);
    let k = Key::new(&[0]);
    let m = rnd();
    println!("THE RELAY'S WORK");
    race(60, &mut [
        ("verify two proofs (with a list)", 0, Box::new(|| assert!(zk::verify(zk::k_spend(), &s.public(), &a) && zk::verify(zk::k_fresh(), &fr.public(), &f)))),
        ("verify one proof, ring ready", 0, Box::new(|| assert!(c.verify(&sx.public(), &b)))),
        ("verify one proof, ring every time", 0, Box::new(|| assert!(zk::verify(k_spend_sealed(), &[sx.public(), ring.public()].concat(), &b)))),
        ("issue a nonce and sign a share", 0, Box::new(|| { let (id, n) = k.nonce(); k.sign(id, &ring, 3, &n, m).unwrap(); })),
    ]);
    assert!(!Fr::zero().eq(&m));
}
