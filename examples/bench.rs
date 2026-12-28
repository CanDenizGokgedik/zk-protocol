//! Proving time only: no network, disk or other work. Median [min, max].
use ark_bn254::Fr;
use std::time::Instant;
use zkproto::zk::*;
fn run(name: &str, mut f: impl FnMut()) {
    f();
    let mut v: Vec<f64> = (0..15).map(|_| { let t = Instant::now(); f(); t.elapsed().as_secs_f64() * 1e3 }).collect();
    v.sort_by(|a, b| a.total_cmp(b));
    println!("{name:<18}{:>9.3} ms  [{:.3}, {:.3}]", v[7], v[0], v[14]);
}
/// How late does a relay answer another request while a list of 16384 people is uploaded? No disk or network.
fn set_load() {
    use ed25519_dalek::{Signer, SigningKey};
    use std::sync::{atomic::{AtomicBool, Ordering::Relaxed}, Mutex};
    use zkproto::{client::*, relay::*, wire::*};
    let ks: Vec<_> = (0..4u8).map(|i| SigningKey::from_bytes(&[i + 1; 32])).collect();
    let p = Params { n: 4, f: 1, q: 3, cap: 1 << DEPTH, fee: 4, seals: None, tokens: vec![], keys: ks.iter().map(|k| k.verifying_key()).collect(), genesis: Default::default() };
    let mut r = Relay::new(0, ks[0].clone(), p);
    let all: Vec<_> = (1..=1u64 << DEPTH).map(|i| {
        let (a, l) = (fr(Fr::from(i)), Fr::from(i));
        let st = step_stmt(&a, 1, &a, &a, &a);
        let c: Vec<_> = (0..3).map(|j| (j, hex(&ks[j].sign(st.as_bytes()).to_bytes()))).collect();
        r.handle(&Msg::new("CERT x").with("kind", "ROLL").with("acct", &a).with("seq", "1").with("new", &a).with("r", &a).with("sigma", &a).with("cert", cert(&c)));
        l
    }).collect();
    let (r, done, ms) = (Mutex::new(r), AtomicBool::new(false), Set::new(RESERVED, &all).msgs());
    let mut wait = vec![];
    let mut each = vec![];
    std::thread::scope(|s| {
        s.spawn(|| { for m in &ms { let t = Instant::now(); assert_eq!(Relay::serve(&r, m).head, "200 OK"); each.push(t.elapsed().as_secs_f64() * 1e3); } done.store(true, Relaxed); });
        while !done.load(Relaxed) {
            let t = Instant::now();
            Relay::serve(&r, &Msg::new("DESCRIBE x"));
            wait.push(t.elapsed().as_secs_f64() * 1e3);
            std::thread::sleep(std::time::Duration::from_micros(200));
        }
    });
    let total: f64 = each.iter().sum();
    each.sort_by(|a, b| a.total_cmp(b));
    wait.sort_by(|a, b| a.total_cmp(b));
    println!("SET {} pieces: total {total:.0} ms, piece median {:.1} ms; other requests meanwhile: {} samples, median {:.3}, 99% {:.3}, max {:.3} ms",
        ms.len(), each[each.len() / 2], wait.len(), wait[wait.len() / 2], wait[wait.len() * 99 / 100], wait[wait.len() - 1]);
}
/// 16 connections, each sending 25 certificates that are written to disk; how long does a request that writes nothing wait meanwhile? No network, a real disk.
fn disk() {
    use ed25519_dalek::{Signer, SigningKey};
    use std::sync::{atomic::{AtomicBool, Ordering::Relaxed}, Mutex};
    use zkproto::{client::*, relay::*, wire::*};
    let ks: Vec<_> = (0..4u8).map(|i| SigningKey::from_bytes(&[i + 1; 32])).collect();
    let p = Params { n: 4, f: 1, q: 3, cap: 1 << DEPTH, fee: 4, seals: None, tokens: vec![], keys: ks.iter().map(|k| k.verifying_key()).collect(), genesis: Default::default() };
    let ms: Vec<_> = (1..=400u64).map(|i| {
        let a = fr(Fr::from(i));
        let c: Vec<_> = (0..3).map(|j| (j, hex(&ks[j].sign(step_stmt(&a, 1, &a, &a, &a).as_bytes()).to_bytes()))).collect();
        Msg::new("CERT x").with("kind", "ROLL").with("acct", &a).with("seq", "1").with("new", &a).with("r", &a).with("sigma", &a).with("cert", cert(&c))
    }).collect();
    for (name, old) in [("old", true), ("new", false)] {
        let path = std::env::temp_dir().join(format!("zkp-disk-{}-{name}", std::process::id()));
        let r = &Mutex::new(Relay::open(0, ks[0].clone(), p.clone(), &path).unwrap());
        let (v, stop, wait, t) = (Mutex::new(vec![]), AtomicBool::new(false), Mutex::new(vec![]), Instant::now());
        std::thread::scope(|s| {
            s.spawn(|| while !stop.load(Relaxed) { let t = Instant::now(); Relay::serve(r, &Msg::new("DESCRIBE x")); wait.lock().unwrap().push(t.elapsed().as_secs_f64() * 1e3); std::thread::sleep(std::time::Duration::from_millis(1)); });
            let hs: Vec<_> = ms.chunks(25).map(|c| { let v = &v; s.spawn(move || for m in c {
                let t = Instant::now();
                let a = if old { r.lock().unwrap().handle(m) } else { Relay::serve(r, m) };
                assert_eq!(a.head, "200 OK");
                v.lock().unwrap().push(t.elapsed().as_secs_f64() * 1e3);
            }) }).collect();
            for h in hs { h.join().unwrap(); }
            stop.store(true, Relaxed);
        });
        let (dt, d) = (t.elapsed().as_secs_f64(), r.lock().unwrap().durable().unwrap());
        let (mut v, mut w) = (v.into_inner().unwrap(), wait.into_inner().unwrap());
        for v in [&mut v, &mut w] { v.sort_by(|a, b| a.total_cmp(b)); }
        let at = |v: &[f64], q: usize| v[(v.len() - 1) * q / 100];
        println!("disk {name}: {:.0} writes/s, median {:.1} ms, max {:.1}; request without a write ({} samples) median {:.3}, 99% {:.1}, max {:.1} ms; {} syncs", 400. / dt, at(&v, 50), at(&v, 100), w.len(), at(&w, 50), at(&w, 99), at(&w, 100), d.2);
        std::fs::remove_file(&path).unwrap();
    }
}
/// How long does an honest SPEND wait while 64 connections keep sending different bad proofs? No network or disk; the attacker uses the same 8 cores.
fn flood() {
    use ark_std::UniformRand;
    use ed25519_dalek::SigningKey;
    use std::sync::{atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed}, Arc, Mutex};
    use zkproto::{client::*, gate::*, relay::*, wire::*};
    let ks: Vec<_> = (0..4u8).map(|i| SigningKey::from_bytes(&[i + 1; 32])).collect();
    let mut a = Client::new(64);
    let p = Params { n: 4, f: 1, q: 3, cap: 1 << DEPTH, fee: 4, seals: None, tokens: vec![], keys: ks.iter().map(|k| k.verifying_key()).collect(), genesis: [(a.acct(), a.commitment())].into() };
    struct Mem(Vec<Mutex<Relay>>);
    impl Net for Mem { fn call(&self, i: usize, m: &Msg) -> Option<Msg> { Some(Relay::serve(&self.0[i], m)) } }
    let net = Mem((0..4).map(|i| Mutex::new(Relay::new(i, ks[i].clone(), p.clone()))).collect());
    let set: Vec<_> = (0..8).map(|_| a.reserve(&net, &p, p.all()).unwrap()).collect();
    let ms: Vec<_> = (0..64).map(|i| a.spend_msg(i / 8, i % 8, "event", &set).unwrap()).collect();
    for s in &ms[0].3 { s.upload(&net, &[0, 1, 2, 3]); }
    let t = Instant::now(); for _ in 0..50 { stamp(Msg::new("x"), WORK); }
    println!("stamp ({WORK} bits) avg. {:.1} ms", t.elapsed().as_secs_f64() * 20.);
    // A separate relay for each scenario: the verdict cache must not make honest requests look cheaper than they are.
    for (i, (name, open, k, work)) in [("idle", false, 0, 0), ("no gate, 64 attackers", true, 64, 0), ("gate, 64 without stamp", false, 64, 0), ("gate, 64 with stamp", false, 64, WORK)].into_iter().enumerate() {
        let r = &net.0[i];
        if open { r.lock().unwrap().gate = Arc::new(Gate::new(1 << 20)); }
        let (stop, n) = (AtomicBool::new(false), AtomicUsize::new(0));
        let (mut v, mut dt) = (vec![], 0.);
        std::thread::scope(|s| {
            for _ in 0..k { s.spawn(|| { let t = Instant::now(); while !stop.load(Relaxed) && t.elapsed().as_secs_f64() < 10. {
                let m = ms[0].0.clone().with("nf", fr(Fr::rand(&mut rand::rngs::OsRng))); // a new proof each time: the cache does not help
                // A refused attacker makes a round trip on the network; its loop should not burn the relay's CPU.
                if Relay::serve(r, &if work > 0 { stamp(m, work) } else { m }).head == "403 INVALID_PROOF" { n.fetch_add(1, Relaxed); } else { std::thread::sleep(std::time::Duration::from_millis(5)); }
            } }); }
            if k > 0 { std::thread::sleep(std::time::Duration::from_millis(300)); }
            let t0 = Instant::now();
            for (m, ..) in &ms {
                if t0.elapsed().as_secs_f64() > 9. { break; }
                let t = Instant::now();
                assert_eq!(Relay::serve(r, m).head, "200 ACK");
                v.push(t.elapsed().as_secs_f64() * 1e3);
            }
            dt = t0.elapsed().as_secs_f64();
            stop.store(true, Relaxed);
        });
        v.sort_by(|a, b| a.total_cmp(b));
        println!("{name:<24} {:>3} SPEND, median {:.1} ms, 95% {:.1}, max {:.0}; verifications caused by the attacker {:.0}/s", v.len(), v[v.len() / 2], v[v.len() * 95 / 100], v[v.len() - 1], n.load(Relaxed) as f64 / dt);
    }
}
/// How long do a joint signature and a `SPEND` take while 64 connections flood all relays with `NONCE`? No network or disk; the attacker uses the same cores and waits 5 ms when refused.
/// "one stamp": a stamp solved once is repeated in all requests.
fn nonces() {
    use ed25519_dalek::SigningKey;
    use std::sync::{atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed}, Arc, Mutex};
    use zkproto::{attest::{self, Ring, Seals}, client::*, gate::*, relay::*, wire::*};
    let ks: Vec<_> = (0..4u8).map(|i| SigningKey::from_bytes(&[i + 1; 32])).collect();
    let mut a = Client::new(64);
    let ring = Ring::new(ks.iter().map(|k| attest::Key::of(k).a).collect(), 2).unwrap();
    let p = Params { n: 4, f: 1, q: 3, cap: 1 << DEPTH, fee: 4, seals: Some(Arc::new(Seals::new(ring))), tokens: vec![], keys: ks.iter().map(|k| k.verifying_key()).collect(), genesis: [(a.acct(), a.commitment())].into() };
    struct Mem(Vec<Mutex<Relay>>);
    impl Net for Mem { fn call(&self, i: usize, m: &Msg) -> Option<Msg> { Some(Relay::serve(&self.0[i], m)) } }
    let net = Mem((0..4).map(|i| Mutex::new(Relay::new(i, ks[i].clone(), p.clone()))).collect());
    for _ in 0..8 { a.reserve(&net, &p, p.all()).unwrap(); }
    let ms: Vec<_> = (0..64).map(|i| a.spend_msg(i / 8, i % 8, "event", &[]).unwrap().0).collect();
    let (ask1, seals) = (Msg::new("NONCE zkp://net/seal"), p.seals.clone().unwrap());
    let old = stamp(ask1.clone(), MAX_WORK);
    for (i, (name, k, m)) in [("idle", 0, &ask1), ("64 no stamp", 64, &ask1), ("64 one stamp", 64, &old)].into_iter().enumerate() {
        let (stop, n) = (AtomicBool::new(false), AtomicUsize::new(0));
        let (mut v, mut w, mut lost) = (vec![], vec![], 0);
        let t0 = Instant::now();
        std::thread::scope(|s| {
            for j in 0..k { let (net, stop, n) = (&net, &stop, &n); s.spawn(move || while !stop.load(Relaxed) {
                if Relay::serve(&net.0[j % 4], m).head == "200 OK" { n.fetch_add(1, Relaxed); } else { std::thread::sleep(std::time::Duration::from_millis(5)); }
            }); }
            std::thread::sleep(std::time::Duration::from_millis(300));
            while t0.elapsed().as_secs_f64() < 12. && v.len() < 200 {
                let t = Instant::now();
                match joint_seal(&net, &p, &seals, RESERVED, a.resv[0].r) { Ok(_) => v.push(t.elapsed().as_secs_f64() * 1e3), Err(_) => lost += 1 }
                if w.len() < 64 { let t = Instant::now(); if Relay::serve(&net.0[i], &ms[w.len()]).head == "200 ACK" { w.push(t.elapsed().as_secs_f64() * 1e3); } else { lost += 1; } }
            }
            stop.store(true, Relaxed);
        });
        let rate = n.load(Relaxed) as f64 / t0.elapsed().as_secs_f64();
        for v in [&mut v, &mut w] { v.sort_by(|a, b| a.total_cmp(b)); if v.is_empty() { v.push(f64::NAN); } }
        let at = |v: &[f64], q: usize| v[(v.len() - 1) * q / 100];
        println!("{name:<12} joint signature ({}) median {:.1}, 95% {:.1}, max {:.0} ms; SPEND ({}) median {:.1}, 95% {:.1} ms; failed {lost}; given to the attacker {rate:.0} nonces/s", v.len(), at(&v, 50), at(&v, 95), at(&v, 100), w.len(), at(&w, 50), at(&w, 95));
    }
}
fn main() {
    if std::env::args().any(|a| a == "nonce") { return nonces(); }
    if std::env::args().any(|a| a == "load") { return flood(); }
    if std::env::args().any(|a| a == "disk") { return disk(); }
    let (sk, z) = (Fr::from(7u64), Fr::from(9u64));
    let r = resv(sk, z, 15, 1);
    let leaves: Vec<_> = (0..47u64).map(Fr::from).chain([r]).collect();
    let (root, path) = tree(&leaves, Some(47));
    let (root0, path0) = (root, path.clone());
    let sp = Spend { sk, rid: z, i: 0, tag: Fr::from(3u64), root, path: path.clone(), zone: 15, w: 1, now: 0, rs: z };
    let bn = Burn { sk, rid: z, zone: 15, root, path, real: [true; SLOTS], w: 1, now: 0, rs: z };
    let cl: Vec<_> = (0..SLOTS).map(|i| closed(nullifier(sk, r, i), true)).collect();
    let fin = (0..SLOTS).map(|i| Some((tree(&cl, Some(i)).1, true))).collect();
    let roll = |root, fin| Roll { now: 0, rs: z, cs: z, sk, b: 0, r0: z, r1: z, new_rid: Fr::from(5u64), new_zone: 15, new_w: 1, new_k: 1, d: 2, f: 1, live: true, rid: z, zone: 15, w: 1, k: 1,
        rroot: root0, rpath: path0.clone(), root, fin };
    let st = roll(tree(&cl, None).0, Fin::Slots(fin));
    let pf = prove(k_spend(), sp.clone());
    let pb = sp.public();
    let k = ed25519_dalek::SigningKey::from_bytes(&[7; 32]);
    run("SPEND at event time", || { ed25519_dalek::Signer::sign(&k, b"zkp-v0|SPEND|event"); });
    run("SPEND proof", || { prove(k_spend(), sp.clone()); });
    run("BURN proof", || { prove(k_burn(), bn.clone()); });
    run("ROLL proof (8 paths)", || { prove(k_roll_slots(), st.clone()); });
    let zs: Vec<_> = (0..SLOTS).map(|i| nullifier(sk, r, i)).collect();
    let (bl, bp) = tree(&[batch(&zs)], Some(0));
    let sb = roll(bl, Fin::Batch([true; SLOTS], bp));
    run("ROLL batch leaf", || { prove(k_roll_batch(), sb.clone()); });
    let nfs: Vec<_> = (100..108u64).map(Fr::from).collect();
    let pl: Vec<_> = nfs.iter().map(|n| Note { nf: *n, rho: z, a: 1, t: z, path: None }.leaf(sk)).collect();
    let cm = Claim { cs: z, sk, b: 0, r0: z, r1: z, open: true, fee: 4, root: tree(&pl, None).0, pay: (0..CLAIMS).map(|i| Note { nf: nfs[i], rho: z, a: 1, t: z, path: Some(tree(&pl, Some(i)).1) }).collect() };
    run("CLAIM proof", || { prove(k_claim(), cm.clone()); });
    let (ar, ap) = tree(&[anchor(1, root0)], Some(0));
    let fr = Fresh { kind: 1, root: root0, s: z, acc: ar, path: ap };
    let sl = Split { x: [z; 2], a: [3, 4], t: [z; 2], s: z };
    run("payment split proof", || { prove(k_split(), sl.clone()); });
    { let c = ark_relations::r1cs::ConstraintSystem::<Fr>::new_ref(); ark_relations::r1cs::ConstraintSynthesizer::generate_constraints(sl.clone(), c.clone()).unwrap(); println!("split constraints {}", c.num_constraints()); }
    run("root refresh proof", || { prove(k_fresh(), fr.clone()); });
    { let c = ark_relations::r1cs::ConstraintSystem::<Fr>::new_ref(); ark_relations::r1cs::ConstraintSynthesizer::generate_constraints(fr.clone(), c.clone()).unwrap(); println!("refresh constraints {}", c.num_constraints()); }
    { let c = ark_relations::r1cs::ConstraintSystem::<Fr>::new_ref(); ark_relations::r1cs::ConstraintSynthesizer::generate_constraints(sp.clone(), c.clone()).unwrap(); println!("SPEND constraints {}", c.num_constraints()); }
    { let c = ark_relations::r1cs::ConstraintSystem::<Fr>::new_ref(); ark_relations::r1cs::ConstraintSynthesizer::generate_constraints(bn.clone(), c.clone()).unwrap(); println!("BURN constraints {}", c.num_constraints()); }
    for (n, c) in [("batch leaf", sb.clone()), ("8 paths", st.clone())] { let cs = ark_relations::r1cs::ConstraintSystem::<Fr>::new_ref(); ark_relations::r1cs::ConstraintSynthesizer::generate_constraints(c, cs.clone()).unwrap(); println!("ROLL {n} constraints {}", cs.num_constraints()); }
    { let cs = ark_relations::r1cs::ConstraintSystem::<Fr>::new_ref(); ark_relations::r1cs::ConstraintSynthesizer::generate_constraints(cm.clone(), cs.clone()).unwrap(); println!("CLAIM constraints {}", cs.num_constraints()); }
    run("SPEND verification", || assert!(verify(k_spend(), &pb, &pf)));
    let pr = prove(k_fresh(), fr.clone());
    let fb = fr.public();
    run("SPEND two separate ver.", || assert!(verify(k_spend(), &pb, &pf) && verify(k_fresh(), &fb, &pr)));
    run("list root (48)", || { tree(&leaves, None); });
    let big: Vec<_> = (0..1u64 << DEPTH).map(Fr::from).collect();
    let t = Instant::now(); tree(&big, None);
    println!("list root ({})  {:.0} ms", big.len(), t.elapsed().as_secs_f64() * 1e3);
    set_load();
    flood();
    disk();
}
