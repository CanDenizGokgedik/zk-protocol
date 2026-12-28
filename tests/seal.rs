//! Sealed votes: the joint key, opening the sum, the `tally` line, and cheating.
use ark_bn254::Fr;
use ark_ec::{AffineRepr, CurveGroup};
use ark_ff::{Field, One, PrimeField, Zero};
use ark_relations::r1cs::ConstraintSystem;
use ed25519_dalek::{SigningKey, VerifyingKey};
use zkproto::{lang::{self, Circuit, Lang}, seal::*};

fn key(i: usize) -> SigningKey { SigningKey::from_bytes(&[i as u8 + 1; 32]) }
fn pubs(n: usize) -> Vec<VerifyingKey> { (0..n).map(|i| key(i).verifying_key()).collect() }
fn deals(n: usize, t: usize) -> Vec<Deal> { (0..n).map(|i| Deal::new("net", &pubs(n), t, i, &key(i))).collect() }
fn group(n: usize, t: usize) -> (Group, Vec<Secret>) {
    let d: Vec<_> = deals(n, t).iter().map(|d| Deal::parse(&d.text(), t, n).unwrap()).collect();
    (Group::new("net", &pubs(n), t, &d).unwrap(), (0..n).map(|i| Secret::new("net", i, &key(i), &d).unwrap()).collect())
}

#[test]
fn only_a_quorum_opens_the_total() {
    let (g, sec) = group(4, 3);
    let g = { let x = Group::parse(&g.text(), 4).unwrap(); assert!(x == g); x };
    let sec: Vec<_> = sec.iter().map(|s| Secret::parse(&s.text(), s.i, &g).unwrap()).collect();
    assert!(Secret::parse(&sec[0].text(), 1, &g).is_none());
    let keys = g.keys(3);
    let votes: Vec<_> = [2, 1, 2, 3, 2, 1].iter().map(|c| Sealed::new(&keys, *c, random())).collect();
    let sum = Sealed::sum(3, &votes);
    let parts: Vec<_> = sec.iter().map(|s| { let p = s.open("job|set", &sum); let q = Part::parse(&p.text()).unwrap(); assert!(q == p); q }).collect();
    let pick = |i: &[usize]| tally(&g, "job|set", &sum, &i.iter().map(|i| parts[*i].clone()).collect::<Vec<_>>(), 6);
    for q in [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3], [3, 1, 0]] { assert_eq!(pick(&q).unwrap(), [2, 3, 1]); }
    assert_eq!(pick(&[0, 1, 2, 3]).unwrap(), [2, 3, 1]);
    assert!(pick(&[0, 1]).is_err() && pick(&[0, 1, 1, 0]).is_err());
    // a share given for another set or job is refused here; so is the share of another sum
    assert!(tally(&g, "job|other", &sum, &parts, 6).is_err());
    let less = Sealed::sum(3, &votes[1..]);
    assert!(tally(&g, "job|set", &less, &parts, 5).is_err());
    let other = sec[2].open("job|set", &less);
    assert!(!other.ok("job|set", &g, &sum));
    // a malicious relay cannot spoil the count with someone else's number or a damaged share: its share is dropped
    for f in [&|t: &str| t.replacen("2;", "3;", 1) as String, &(|t: &str| { let v: Vec<_> = t.split(';').map(String::from).collect(); let o: Vec<_> = other.text().split(';').map(String::from).collect(); format!("{};{};{}", v[0], o[1], v[2]) })] as [&dyn Fn(&str) -> String; 2] {
        let bad = Part::parse(&f(&parts[2].text())).unwrap();
        assert!(!bad.ok("job|set", &g, &sum));
        assert!(tally(&g, "job|set", &sum, &[bad.clone(), parts[0].clone(), parts[1].clone()], 6).is_err());
        assert_eq!(tally(&g, "job|set", &sum, &[bad, parts[0].clone(), parts[1].clone(), parts[3].clone()], 6).unwrap(), [2, 3, 1]);
    }
    // if the numbers do not add up no result is given
    assert!(tally(&g, "job|set", &sum, &parts, 7).is_err() && tally(&g, "job|set", &sum, &parts, 5).is_err());
    assert_eq!(set_id(&["a".into(), "b".into()]), set_id(&["b".into(), "a".into()]));
    assert_ne!(set_id(&["a".into(), "b".into()]), set_id(&["a".into()]));
}

#[test]
fn a_cheating_dealer_is_named() {
    let (n, t) = (4, 3);
    let d = deals(n, t);
    let ks = pubs(n);
    let new = |d: &[Deal]| Group::new("net", &ks, t, d);
    new(&d).unwrap();
    assert!(Group::new("other", &ks, t, &d).is_err() && new(&d[..3]).is_err());
    // missing, repeated or misordered deals; another relay's signature
    for v in [vec![0, 1, 2, 2], vec![1, 0, 2, 3]] { assert!(new(&v.iter().map(|i| d[*i].clone()).collect::<Vec<_>>()).is_err()); }
    let with = |x: Deal| { let mut v = d.clone(); v[2] = x; v };
    assert!(new(&with(Deal::new("net", &ks, t, 2, &key(9)))).err().unwrap().contains("relay 2"));
    assert!(new(&with(Deal::new("net", &ks, t - 1, 2, &key(2)))).is_err()); // lowering the threshold
    // a share for relay 1 encrypted with the wrong key (does not open): only relay 1 notices, and it knows the culprit by name
    let mut wrong = ks.clone();
    wrong[1] = key(8).verifying_key();
    let v = with(Deal::new("net", &wrong, t, 2, &key(2)));
    new(&v).unwrap();
    assert!(Secret::new("net", 1, &key(1), &v).err().unwrap().contains("relay 2") && Secret::new("net", 0, &key(0), &v).is_ok());
    // every field in the text is bound to the signature; copying someone's commitment also fails the constant term proof
    let text = d[2].text();
    let w: Vec<_> = text.trim_end().split(' ').map(String::from).collect();
    let o: Vec<_> = d[1].text().trim_end().split(' ').map(String::from).collect();
    for i in 2..6 { let mut x = w.clone(); x[i] = o[i].clone(); assert!(new(&with(Deal::parse(&x.join(" "), t, n).unwrap())).is_err(), "{i}"); }
    // deals with a correct signature and cheating content: relay 2 signs again with its own key
    let resign = |x: [&String; 3]| { let b = format!("2 {} {} {}", x[0], x[1], x[2]); let sig = ed25519_dalek::Signer::sign(&key(2), format!("zkp-deal-v1|net|{b}").as_bytes()); with(Deal::parse(&format!("zkp-deal-v1 {b} {}", zkproto::wire::hex(&sig.to_bytes())), t, n).unwrap()) };
    new(&resign([&w[2], &w[3], &w[4]])).unwrap();
    assert!(new(&resign([&o[2], &o[3], &w[4]])).err().unwrap().contains("relay 2")); // copying relay 1's commitment with its proof
    let two: Vec<_> = Deal::new("net", &ks, t, 2, &key(2)).text().trim_end().split(' ').map(String::from).collect();
    let v = resign([&w[2], &w[3], &two[4]]); // properly encrypted shares that do not match the commitment
    new(&v).unwrap();
    for i in 0..n { assert!(Secret::new("net", i, &key(i), &v).err().unwrap().contains("relay 2")); }
    for bad in ["", "zkp-deal-v1", &text.replacen(" 2 ", " 4 ", 1), &text.replace(',', "")] { assert!(Deal::parse(bad, t, n).is_none()); }
    assert!(new(&with(Deal::parse(&text[..text.len() - 5], t, n).unwrap())).is_err()); // a short signature
    assert!(Deal::parse(&text, t + 1, n).is_none() && Deal::parse(&text, t, n + 1).is_none());
}

const POLL: &str = "input choice\noutput y = choice * 0\ntally choice 3\nmark me";
fn vote(g: &Group, choice: u64) -> Circuit {
    let mut c = Circuit::empty(Lang::parse(POLL).unwrap());
    (c.x.scope, c.x.ask) = (77.into(), 0.into());
    c.x.secret.insert("me".into(), 5.into());
    c.x.secret.insert("choice".into(), choice.into());
    c.seal_with(g);
    c
}
fn holds(c: &Circuit, p: &[Fr]) -> bool { let cs = ConstraintSystem::new_ref(); c.constrain(cs.clone(), p).is_ok() && cs.is_satisfied().unwrap() }

#[test]
fn the_circuit_seals_exactly_one_choice() {
    let (g, sec) = group(4, 3);
    let keys = g.keys(3);
    let mut votes = vec![];
    for choice in 1..=3 {
        let c = vote(&g, choice).solve(&[]).unwrap();
        let p = c.public();
        assert!(holds(&c, &p));
        // the circuit's seal equals the library's
        let s = Sealed::read(&keys, &p[p.len() - width(3)..]).unwrap();
        assert!(s == Sealed::new(&keys, choice as usize, c.x.r.unwrap()) && s.public(&keys) == p[p.len() - width(3)..]);
        // the circuit binds everything but until (0) and ask (3); those two are bound by the proof itself (in the test below)
        for i in (0..p.len()).filter(|i| ![0, 3].contains(i)) { let mut q = p.clone(); q[i] += Fr::one(); assert!(!holds(&c, &q), "{i}"); }
        votes.push(s);
    }
    let sum = Sealed::sum(3, &votes);
    let parts: Vec<_> = sec[..3].iter().map(|s| s.open("x", &sum)).collect();
    assert_eq!(tally(&g, "x", &sum, &parts, 3).unwrap(), [1, 1, 1]);
    for bad in [0, 4, 5, u64::MAX] { let c = vote(&g, bad); assert!(!holds(&c, &c.public()) && c.solve(&[]).err().unwrap().contains("tally choice 3"), "{bad}"); }
    // double weight or a negative vote: add G to C with the same r
    let c = vote(&g, 2).solve(&[]).unwrap();
    let p = c.public();
    let at = p.len() - width(3);
    for (i, neg) in [(0, false), (1, false), (0, true)] {
        let mut s = Sealed::read(&keys, &p[at..]).unwrap();
        s.c[i] = if neg { s.c[i] - Pt::generator() } else { s.c[i] + Pt::generator() }.into_affine();
        assert!(!holds(&c, &[&p[..at], &s.public(&keys)].concat()));
    }
    // a seal with another key: the vote could not be opened
    assert!(Sealed::read(&group(4, 3).0.keys(3), &p[at..]).is_none() && Sealed::read(&g.keys(2), &p[at..]).is_none());
    // extreme randomness
    for r in [Sc::zero(), Sc::one(), -Sc::one()] { let mut c = vote(&g, 1); c.x.r = Some(r); let c = c.solve(&[]).unwrap(); let p = c.public(); assert!(holds(&c, &p) && Sealed::read(&keys, &p[at..]).unwrap() == Sealed::new(&keys, 1, r)); }
    // a point outside the subgroup is refused: (0, -1) is on the curve and has order 2
    let mut q = p[at..].to_vec();
    (q[1], q[2]) = (Fr::zero(), -Fr::one());
    assert!(Sealed::read(&keys, &q).is_none());
}

/// A cheating client: give 1 to the rest of the program and 2 to the seal. An attacker who knows all witnesses combines the two.
#[test]
fn the_seal_is_tied_to_the_shown_choice() {
    let (g, _) = group(4, 3);
    let src = "input choice\noutput y = choice\ntally choice 3";
    let make = |choice: u64, r: Sc| { let mut c = Circuit::empty(Lang::parse(src).unwrap()); c.x.secret.insert("choice".into(), choice.into()); c.seal_with(&g); c.x.r = Some(r); c.solve(&[]).unwrap() };
    let r = random();
    let (a, b) = (make(1, r), make(2, r));
    let wit = |c: &Circuit| { let cs = ConstraintSystem::new_ref(); c.constrain(cs.clone(), &c.public()).unwrap(); let w = cs.borrow().unwrap().witness_assignment.clone(); (cs, w) };
    let ((_, wa), (cs, wb)) = (wit(&a), wit(&b));
    let (pa, pb) = (a.public(), b.public());
    let y = pa.len() - width(3) - 1; // `output y`
    assert!(pa[y] == Fr::one() && pb[y] == Fr::from(2));
    let mut w = wb.clone();
    let shown = 2 * pa.len(); // each public value uses two witnesses; then choice and me
    for i in [2 * y, 2 * y + 1, shown, shown + 1] { w[i] = wa[i]; }
    assert!(w != wb && wa[shown] == Fr::one() && wb[shown] == Fr::from(2));
    let mut p = pb.clone();
    p[y] = pa[y];
    { let mut c = cs.borrow_mut().unwrap(); c.witness_assignment = w; c.instance_assignment = [vec![Fr::one()], p].concat(); }
    assert!(!cs.is_satisfied().unwrap());
    // the only obstacle is the constraint tying choice and seal; the others are satisfied
    let m = { cs.finalize(); cs.to_matrices().unwrap() };
    let c = cs.borrow().unwrap();
    let z = [c.instance_assignment.clone(), c.witness_assignment.clone()].concat();
    let dot = |r: &[(Fr, usize)]| r.iter().map(|(k, i)| *k * z[*i]).sum::<Fr>();
    assert_eq!((0..m.a.len()).filter(|&i| dot(&m.a[i]) * dot(&m.b[i]) != dot(&m.c[i])).count(), 1);
}

#[test]
fn a_sealed_vote_is_proved_and_the_language_guards_it() {
    let (g, _) = group(4, 3);
    let l = Lang::parse(POLL).unwrap();
    let t = std::time::Instant::now();
    let pk = lang::setup(&l).unwrap();
    let k = lang::keys(&pk).unwrap();
    let t1 = t.elapsed();
    let c = vote(&g, 3).solve(&[]).unwrap();
    let (p, t) = (c.public(), std::time::Instant::now());
    let proof = lang::prove(&k, c.clone()).unwrap();
    println!("{} constraints, key {} KB, setup {t1:?}, proof {:?}", c.size().unwrap(), pk.len() >> 10, t.elapsed());
    assert!(zkproto::run::verify(&lang::vk(&k), &p, &proof));
    for i in 0..p.len() { let mut q = p.clone(); q[i] += Fr::one(); assert!(!zkproto::run::verify(&lang::vk(&k), &q, &proof), "{i}"); }
    // sending the same vote again sends the same seal; another person, choice or job uses other randomness
    let r = |f: &dyn Fn(&mut Circuit)| { let mut c = vote(&g, 3); f(&mut c); c.seal_with(&g); c.x.r.unwrap() };
    let base = r(&|_| ());
    assert_eq!(base, c.x.r.unwrap());
    for f in [&|c: &mut Circuit| { c.x.secret.insert("me".into(), 6.into()); }, &|c: &mut Circuit| { c.x.secret.insert("choice".into(), 2.into()); }, &|c: &mut Circuit| c.x.scope = 78.into()] as [&dyn Fn(&mut Circuit); 3] { assert_ne!(base, r(f)); }
    // no seal is made without the key
    let mut c = Circuit::empty(l);
    c.x.secret.insert("choice".into(), 1.into());
    assert!(c.solve(&[]).err().unwrap().contains("joint key"));
    for bad in ["tally x 3", "input x\ntally x", "input x\ntally x 1", "input x\ntally x 9", "input x\ntally x 3 4", "input x\ntally x 3\ntally x 3", "tally me 3", "let y = me + 1\ntally y 3", "let y = 1 == 1\ntally y 3", "input tally\nassert tally == 1"] { assert!(Lang::parse(bad).is_err(), "{bad}"); }
    assert!(Sc::from(31u64).pow((-Sc::one() * Sc::from(2u64).inverse().unwrap()).into_bigint()) == -Sc::one());
}

/// The proof a relay relies on: needs no setup, is bound to the result, and shows a single choice.
#[test]
fn a_seal_proof_cannot_be_moved_or_forged() {
    let (g, _) = group(4, 3);
    let keys = g.keys(3);
    let r = random();
    for choice in 1..=3 {
        let s = Sealed::new(&keys, choice, r);
        let p = attest("is A", &keys, &s, r);
        assert!(attested("is A", &keys, &s, &p));
        assert!(!attested("is B", &keys, &s, &p) && !attested("is A", &g.keys(2), &s, &p) && !attested("is A", &group(4, 3).0.keys(3), &s, &p));
        assert!(!attested("is A", &keys, &Sealed::new(&keys, choice % 3 + 1, r), &p) && !attested("is A", &keys, &s, &p[32..]) && !attested("is A", &keys, &s, &[]));
        for i in 0..p.len() / 32 { let mut q = p.clone(); q[32 * i] ^= 1; assert!(!attested("is A", &keys, &s, &q), "{i}"); }
        assert!(!attested("is A", &keys, &s, &attest("is A", &keys, &s, random()))); // a copier who does not know r
    }
    // two votes, no vote, double weight, subtracting from someone else: no proof comes out even if `r` is known
    let add = |c: [i64; 3]| { let mut s = Sealed::new(&keys, 0, r); for (x, n) in s.c.iter_mut().zip(c) { *x = (*x + Pt::generator() * Sc::from(n)).into_affine(); } s };
    assert!(attested("x", &keys, &add([0, 1, 0]), &attest("x", &keys, &add([0, 1, 0]), r)));
    for c in [[0, 0, 0], [1, 1, 0], [1, 1, 1], [2, 0, 0], [-1, 1, 1], [2, -1, 0], [0, 0, -1]] { let s = add(c); assert!(!attested("x", &keys, &s, &attest("x", &keys, &s, r)), "{c:?}"); }
}
