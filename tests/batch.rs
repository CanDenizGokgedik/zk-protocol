//! Batch verification of proofs: must give the same result as verifying one by one, and a bad proof must not affect others.
use ark_bn254::{Bn254, Fr, G1Projective};
use ark_ec::{AffineRepr, CurveGroup};
use ark_ff::UniformRand;
use ark_groth16::{prepare_verifying_key, Groth16, Proof};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_snark::SNARK;
use ark_std::rand::{rngs::StdRng, SeedableRng};
use ed25519_dalek::{Signer, SigningKey};
use std::{collections::HashMap, sync::{Arc, Mutex}, time::{Duration, Instant}};
use zkproto::{batch::*, client::*, gate::*, relay::*, wire::*, zk};

fn rnd() -> Fr { Fr::rand(&mut rand::rngs::OsRng) }
fn split(a: u64) -> (Vec<Fr>, Vec<u8>) {
    let s = zk::Split { x: [rnd(), rnd()], a: [a, 3], t: [rnd(), rnd()], s: rnd() };
    (s.public(), zk::prove(zk::k_split(), s))
}
fn one((u, p): &(Vec<Fr>, Vec<u8>)) -> Check { Check::plain(zk::k_split(), u, p).unwrap() }
fn all(v: &[(Vec<Fr>, Vec<u8>)]) -> bool { all_ok(&v.iter().map(one).collect::<Vec<_>>()) }

#[test]
fn a_batch_says_what_single_checks_say() {
    let v: Vec<_> = (0..5).map(split).collect();
    for n in 1..=5 { assert!(all(&v[..n])); }
    // a single wrong input anywhere, or someone else's proof, fails the whole batch
    for i in 0..5 { for j in 0..3 { let mut w = v.clone(); w[i].0[j] += Fr::from(1u64); assert!(!all(&w), "{i} {j}"); } }
    let mut w = v.clone();
    (w[1].1, w[3].1) = (v[3].1.clone(), v[1].1.clone());
    assert!(!all(&w));
    // two errors that cancel out: without random coefficients the sum would still hold
    let d = G1Projective::rand(&mut rand::rngs::OsRng);
    let bend = |p: &[u8], d: G1Projective, a: bool| {
        let mut p = Proof::<Bn254>::deserialize_compressed(p).unwrap();
        if a { p.a = (p.a + d).into_affine() } else { p.c = (p.c + d).into_affine() }
        let mut o = vec![]; p.serialize_compressed(&mut o).unwrap(); o
    };
    let mut w = v.clone();
    (w[0].1, w[4].1) = (bend(&v[0].1, d, false), bend(&v[4].1, -d, false));
    assert!(!zk::verify(zk::k_split(), &w[0].0, &w[0].1) && !all(&w));
    let mut w = v.clone();
    w[2].1 = bend(&v[2].1, d, true);
    assert!(!all(&w));
    // a malformed one never enters the batch
    let (u, p) = &v[0];
    assert!(Check::plain(zk::k_split(), &u[..2], p).is_none() && Check::plain(zk::k_split(), u, &p[..127]).is_none() && Check::plain(zk::k_split(), u, &[p.clone(), vec![0]].concat()).is_none() && Check::plain(zk::k_split(), u, &[255; 128]).is_none());
}

#[test]
fn different_circuits_share_a_batch() {
    let v: Vec<_> = (0..2).map(split).collect();
    // another setup of the same relation: separate key, separate proof
    let other = |t: [Fr; 2]| zk::Split { x: [Fr::from(1u64); 2], a: [4, 3], t, s: Fr::from(2u64) };
    let (pk, vk) = Groth16::<Bn254>::circuit_specific_setup(other([rnd(); 2]), &mut StdRng::seed_from_u64(77)).unwrap();
    let k: &'static zk::Keys = Box::leak(Box::new(zk::Keys { pk, vk: prepare_verifying_key(&vk) }));
    let c = other([rnd(), rnd()]);
    let (u, p) = (c.public(), zk::prove(k, c));
    let two = || Check::plain(k, &u, &p).unwrap();
    assert!(all_ok(&[one(&v[0]), two(), one(&v[1]), two()]));
    // does not pass under the other key
    assert!(!all_ok(&[one(&v[0]), Check::plain(zk::k_split(), &u, &p).unwrap(), two()]));
    // same constant part, another key
    let mut vk2 = k.vk.vk.clone();
    vk2.alpha_g1 = (vk2.alpha_g1 + vk2.alpha_g1).into_affine();
    let k2: &'static zk::Keys = Box::leak(Box::new(zk::Keys { pk: k.pk.clone(), vk: prepare_verifying_key(&vk2) }));
    assert!(!all_ok(&[two(), Check::plain(k2, &u, &p).unwrap()]));
    // same key, two constant parts, like the rings of two networks
    let c = other([rnd(), rnd()]);
    let c = zk::Split { s: rnd(), ..c };
    let (w, q) = (c.public(), zk::prove(k, c));
    let ring = |x: Fr, u: &[Fr], p: &[u8]| Check::new(k, k.vk.vk.gamma_abc_g1[0].into_group() + k.vk.vk.gamma_abc_g1[3] * x, 2, &u[..2], p).unwrap();
    assert!(all_ok(&[ring(u[2], &u, &p), ring(w[2], &w, &q)]) && !all_ok(&[ring(u[2], &u, &p), ring(u[2], &w, &q)]));
    // same key, another constant part: inputs must not mix
    let g = &k.vk.vk.gamma_abc_g1;
    let fixed = || Check::new(k, g[0].into_group() + g[3] * u[2], 2, &u[..2], &p).unwrap();
    assert!(all_ok(&[two(), fixed(), one(&v[0])]) && !all_ok(&[two(), Check::new(k, g[0].into_group(), 2, &u[..2], &p).unwrap()]));
}

#[test]
fn a_line_never_checks_a_proof_twice_at_once() {
    let l: Line<u8> = Line::default();
    let (id, job) = (|i: u8| [i; 32], Arc::new(0u8));
    let none = |_: &[u8; 32]| false;
    // two are too few: verified alone
    let w1 = l.join(id(1), 0, &job);
    assert_eq!(l.lead(id(0), &job, none).unwrap().jobs.len(), 1);
    let mut w: Vec<_> = (2..30).map(|i| l.join(id(i), i as u32, &job)).collect();
    let run = l.lead(id(0), &job, |k| *k == id(29)).unwrap();
    let got: Vec<u8> = run.jobs.iter().map(|x| x.0[0]).collect();
    assert_eq!(got.len(), MOST);
    assert_eq!(got[..3], [0, 28, 27]); // those with the most work first; one with a known verdict (29) is not taken
    assert!(l.lead(id(28), &job, none).is_none() && l.running(&id(28)) && !l.running(&id(1)));
    let next = l.lead(id(1), &job, none).unwrap();
    assert!(next.jobs.iter().all(|x| !got.contains(&x.0[0])));
    drop((run, next));
    assert!(!l.running(&id(28)));
    // two requests wait for the same job: if one gives up, the other stays in line
    let (a, b) = (l.join(id(50), 18, &job), l.join(id(50), 18, &job));
    let n = l.waiting();
    drop(a); assert_eq!(l.waiting(), n);
    drop(b); assert_eq!(l.waiting(), n - 1);
    // after a bad proof no batches are formed for a while
    let singles = || (0..).take_while(|_| l.lead(id(0), &job, none).unwrap().jobs.len() == 1).count() as u32; // the last one is a batch
    assert_eq!(singles(), 0);
    let mut most = PAUSE.0;
    for _ in 0..7 { l.done(false); assert_eq!(singles(), most); most = (2 * most).min(PAUSE.1); }
    assert_eq!(most, PAUSE.1); // the pause does not grow without bound
    // a good batch finishing at the same time does not shorten the current pause, but resets the next one
    l.done(false); l.done(true);
    assert_eq!(singles(), PAUSE.1);
    l.done(false);
    assert_eq!(singles(), PAUSE.0);
    w.clear(); drop(w1);
    assert_eq!(l.waiting(), 0);
}

/// Payment certificates waiting at a full gate are checked in one batch; every request gets its own answer.
#[test]
fn waiting_payment_certificates_are_checked_together() {
    let ks: Vec<_> = (0..4u8).map(|i| SigningKey::from_bytes(&[i + 1; 32])).collect();
    let p = Params { n: 4, f: 1, q: 3, cap: 1 << zk::DEPTH, fee: 4, seals: None, tokens: vec![], keys: ks.iter().map(|k| k.verifying_key()).collect(), genesis: HashMap::new() };
    let r = Mutex::new(Relay::new(0, ks[0].clone(), p));
    let g = Arc::new(Gate::new(1));
    r.lock().unwrap().gate = g.clone();
    let make = |i: u64, spoil: u8| {
        let (u, mut pf) = split(i);
        if spoil == 1 { pf = split(i).1; }
        let (nf, x) = (fr(rnd()), fr(zk::mix(zk::split(u[0], u[1]), u[2])));
        let sigs = if spoil == 2 { 2 } else { 3 };
        let c = cert(&(0..sigs).map(|j| (j, hex(&ks[j].sign(spend_stmt(&nf, &x, 15).as_bytes()).to_bytes()))).collect::<Vec<_>>());
        stamp(Msg::new("CERT zkp://net/pool").with("kind", "PAID").with("nf", nf).with("l1", fr(u[0])).with("l2", fr(u[1])).with("vc", fr(u[2])).with("zone", "15").with("split", hex(&pf)).with("cert", c), WORK)
    };
    let send = |ms: &[Msg]| -> Vec<String> {
        let full = g.enter(WORK).unwrap();
        std::thread::scope(|s| {
            let hs: Vec<_> = ms.iter().map(|m| { let r = &r; s.spawn(move || Relay::serve(r, m).head) }).collect();
            let t = Instant::now();
            while g.line.waiting() < ms.len() { assert!(t.elapsed() < Duration::from_secs(4), "they could not get in line"); std::thread::sleep(Duration::from_millis(1)); }
            drop(full);
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        })
    };
    let made = || *g.line.made.lock().unwrap();
    let good: Vec<_> = (0..12).map(|i| make(i, 0)).collect();
    assert_eq!(send(&good), vec!["200 OK"; 12]);
    assert_eq!(made(), (1, 12));
    // a bad proof fails only its own request; a missing signature fails even with a correct proof
    let mixed: Vec<_> = (0..6).map(|i| make(i, [0, 1, 0, 2, 0, 0][i as usize])).collect();
    let a = send(&mixed);
    for (i, h) in a.iter().enumerate() { match i { 1 => assert_eq!(h, "403 BAD_SPLIT"), 3 => assert!(h.starts_with("403") && h != "403 BAD_SPLIT", "{h}"), _ => assert_eq!(h, "200 OK") } }
    assert!(made().0 >= 2);
    // for a while after that no batches are formed, and answers are still right
    let more: Vec<_> = (0..4).map(|i| make(i, 0)).collect();
    assert_eq!(send(&more), vec!["200 OK"; 4]);
    assert_eq!((g.free(), g.line.waiting()), (1, 0));
}
