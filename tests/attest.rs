//! Membership without a list: the joint signature and the circuits that verify it.
use ark_bn254::Fr;
use ark_ec::CurveGroup;
use ark_ff::{UniformRand, Zero};
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystem};
use zkproto::{attest::*, zk::{self, *}};

fn rnd() -> Fr { Fr::rand(&mut rand::rngs::OsRng) }
fn ring(n: usize, need: usize) -> (Vec<Key>, Ring) {
    let k: Vec<_> = (0..n).map(|i| Key::new(&[7, i as u8])).collect();
    let r = Ring::new(k.iter().map(|k| k.a).collect(), need).unwrap();
    (k, r)
}
fn seal(k: &[Key], ring: &Ring, who: &[usize], m: Fr) -> Option<Seal> {
    let ids: Vec<_> = who.iter().map(|&i| (i, k[i].nonce())).collect();
    let s = Session::new(ids.iter().map(|(i, n)| (*i, k[*i].a, n.1)).collect(), m);
    let set = who.iter().map(|i| 1u64 << i).sum();
    let parts: Option<Vec<_>> = ids.iter().map(|(i, n)| Some((*i, k[*i].sign(n.0, ring, set, &s.r, m)?))).collect();
    s.finish(&parts?)
}
fn holds(c: impl ConstraintSynthesizer<Fr>) -> bool { let cs = ConstraintSystem::<Fr>::new_ref(); c.generate_constraints(cs.clone()).unwrap(); cs.is_satisfied().unwrap() }
fn spend() -> (Spend, Fr) {
    let (sk, rid) = (rnd(), rnd());
    (Spend { sk, rid, i: 5, tag: rnd(), root: Fr::zero(), path: Path::empty(), zone: 0b1111, w: 3 | GEO, now: 0, rs: Fr::zero() }, resv(sk, rid, 0b1111, 3 | GEO))
}
fn pass() -> (Pass, Fr) {
    let (sk, base, zone) = (rnd(), rnd(), 0b1111);
    let note = Note { nf: rnd(), rho: zoned(base, zone), a: 41, t: rnd(), path: None };
    let leaf = note.leaf(sk);
    (Pass { sk, note, base, zone, tag: rnd(), root: Fr::zero(), path: Path::empty(), cs: Fr::zero() }, leaf)
}

/// Any `f+1` relays can sign; a false share is identified by name; a nonce is used once; message, set and ring are bound to the signature.
#[test]
fn any_f_plus_one_relays_can_seal() {
    let (k, r) = ring(4, 2);
    let m = message(LOCKED, rnd());
    for a in 0..4 { for b in a + 1..4 {
        let s = seal(&k, &r, &[a, b], m).unwrap();
        assert!(r.verify(&s, m) && !r.verify(&s, message(LOCKED, rnd())));
        assert!(!r.verify(&Seal { who: s.who.rotate_left(1), ..s.clone() }, m) && !r.verify(&Seal { s: s.s + s.c, ..s.clone() }, m));
    } }
    // no signature for a set that is too small or too large, for a relay not in the set, or with a small-order nonce
    assert!(seal(&k, &r, &[1], m).is_none() && seal(&k, &r, &[0, 1, 2], m).is_none());
    let (id, n) = k[3].nonce();
    assert!(k[3].sign(id, &r, 0b11, &n, m).is_none());
    let small = Point::new_unchecked(Fr::zero(), -Fr::from(1u64));
    let (id, n) = k[0].nonce();
    assert!(small.is_on_curve() && k[0].sign(id, &r, 0b11, &[small, n[1]], m).is_none());
    // the same nonce is not used twice; a wrong share is traced to its owner
    let ids = [k[0].nonce(), k[1].nonce()];
    let s = Session::new(vec![(0, k[0].a, ids[0].1), (1, k[1].a, ids[1].1)], m);
    let p = [k[0].sign(ids[0].0, &r, 0b11, &s.r, m).unwrap(), k[1].sign(ids[1].0, &r, 0b11, &s.r, m).unwrap()];
    assert!(k[0].sign(ids[0].0, &r, 0b11, &s.r, m).is_none());
    assert!(s.check(0, p[0]) && s.check(1, p[1]) && !s.check(1, p[0]) && !s.check(2, p[0]));
    assert!(s.finish(&[(0, p[0]), (1, p[0])]).is_none() && s.finish(&[(0, p[0])]).is_none());
    // the number of open nonces is bounded; the oldest is dropped, the latest stay
    let (first, last) = (k[2].nonce_within(4), k[2].nonce_within(4));
    for _ in 0..3 { let _ = k[2].nonce_within(4); }
    assert!(k[2].sign(last.0, &r, 0b1100, &last.1, m).is_some());
    let s = Session::new(vec![(2, k[2].a, first.1), (3, k[3].a, k[3].nonce().1)], m);
    assert!(k[2].sign(first.0, &r, 0b1100, &s.r, m).is_none());
}

/// Why the key proof is needed: with a key that cancels the other, a single malicious relay signs for two. But it cannot produce the proof for that key.
#[test]
fn a_rogue_key_needs_a_proof_it_cannot_give() {
    let (honest, evil) = (Key::new(b"honest"), Key::new(b"evil"));
    let rogue = (evil.a - honest.a).into_affine();
    let m = message(LOCKED, rnd());
    // the sum of the two keys is a key the malicious one knows: a signature by one counts as two
    let alone = Ring::new(vec![evil.a], 1).unwrap();
    let e = Key::new(b"evil");
    let (id, n) = e.nonce();
    let s = Session::new(vec![(0, evil.a, n)], m);
    let x = e.sign(id, &alone, 1, &s.r, m).unwrap();
    let one = s.finish(&[(0, x)]).unwrap();
    assert!(Ring::new(vec![honest.a, rogue], 2).unwrap().verify(&Seal { who: 0b11, ..one }, m));
    assert!(proven("net", &honest.a, honest.proof("net")) && !proven("other", &honest.a, honest.proof("net")));
    assert!(!proven("net", &rogue, evil.proof("net")) && !proven("net", &rogue, honest.proof("net")));
    // the same key does not count twice
    assert!(Ring::new(vec![honest.a, honest.a], 2).is_none());
}

/// The circuit accepts the same as the native check: networks of every size, missing signatures, empty places, another leaf, kind and ring.
#[test]
fn the_circuit_accepts_exactly_the_sealed_leaf() {
    let mut size = None;
    for (n, need) in [(4, 2), (12, 4), (64, 22)] {
        let (k, r) = ring(n, need);
        let (s, leaf) = spend();
        let good = seal(&k, &r, &(n - need..n).collect::<Vec<_>>(), message(LOCKED, leaf)).unwrap();
        let c = SpendSealed { s, seal: good.clone(), ring: r.clone() };
        let cs = ConstraintSystem::<Fr>::new_ref();
        c.clone().generate_constraints(cs.clone()).unwrap();
        assert!(cs.is_satisfied().unwrap(), "{n}");
        assert_eq!(*size.get_or_insert(cs.num_constraints()), cs.num_constraints()); // one setup is enough for every network
        let with = |x: Seal| holds(SpendSealed { seal: x, ..c.clone() });
        assert!(!with(Seal { who: good.who ^ 1 ^ (1 << (n - 1)), ..good.clone() }) && !with(Seal { s: good.s + good.c, ..good.clone() }) && !with(Seal { c: good.c + good.c, ..good.clone() }) && !with(blank()));
        // a valid signature by one cannot be completed with empty places
        let one = Ring::new(vec![k[0].a], 1).unwrap();
        let few = seal(&k, &one, &[0], message(LOCKED, leaf)).unwrap();
        assert!(holds(SpendSealed { seal: few.clone(), ring: one, ..c.clone() }) && !with(few.clone()));
        if n < 64 { assert!(!with(Seal { who: ((1u64 << need) - 2) << n | 1, ..few })); }
        // the other's leaf or kind
        assert!(!holds(SpendSealed { s: spend().0, ..c.clone() }));
        let kind = seal(&k, &r, &(0..need).collect::<Vec<_>>(), message(NOTE, leaf)).unwrap();
        assert!(!with(kind));
    }
}

/// End-to-end proof: a verifier that adds the ring's shares in advance decides the same as the library's; another network's proof is refused.
#[test]
fn sealed_spends_and_passes_verify() {
    let (k, r) = ring(12, 2);
    let other = Ring::new((0..12).map(|i| Key::new(&[9, i]).a).collect(), 2).unwrap();
    let full = |own: &[Fr], r: &Ring| [own, &r.public()].concat();
    let try_ = |keys: &'static zk::Keys, own: Vec<Fr>, pf: Vec<u8>| {
        let (c, x) = (Checker::new(keys, &r), Checker::new(keys, &other));
        assert!(c.verify(&own, &pf) && zk::verify(keys, &full(&own, &r), &pf));
        assert!(!x.verify(&own, &pf) && !zk::verify(keys, &full(&own, &other), &pf));
        for i in 0..own.len() { let mut o = own.clone(); o[i] += Fr::from(1u64); assert!(!c.verify(&o, &pf), "{i}"); }
        assert!(!c.verify(&own[1..], &pf) && !c.verify(&own, &pf[1..]) && !c.verify(&own, &[&pf[..], &[0]].concat()));
    };
    let (s, leaf) = spend();
    let c = SpendSealed { s, seal: seal(&k, &r, &[3, 9], message(LOCKED, leaf)).unwrap(), ring: r.clone() };
    try_(k_spend_sealed(), c.public(), prove(k_spend_sealed(), c));
    let (s, leaf) = pass();
    let c = PassSealed { s, seal: seal(&k, &r, &[0, 11], message(NOTE, leaf)).unwrap(), ring: r.clone() };
    assert!(holds(c.clone()));
    try_(k_pass_sealed(), c.public(), prove(k_pass_sealed(), c));
}

mod protocol {
    use super::*;
    use ed25519_dalek::SigningKey;
    use std::sync::{Arc, Mutex};
    use zkproto::{client::*, relay::*, wire::*};

    fn key(i: usize) -> SigningKey { SigningKey::from_bytes(&[i as u8 + 1; 32]) }
    fn params(n: usize, f: usize, q: usize, sealed: bool, cs: &[&Client]) -> Params {
        let ring = Ring::new((0..n).map(|i| Key::of(&key(i)).a).collect(), f + 1).unwrap();
        Params { n, f, q, cap: 1 << DEPTH, fee: 4, seals: sealed.then(|| Arc::new(Seals::new(ring))), tokens: vec![], keys: (0..n).map(|i| key(i).verifying_key()).collect(), genesis: cs.iter().map(|c| (c.acct(), c.commitment())).collect() }
    }
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Bad { Silent, Order, Zero, Part, Late, Refuse }
    /// The relays and all outgoing messages; `bad`: misbehaves in the signing round
    struct Mem { r: Vec<Mutex<Relay>>, seen: Mutex<Vec<Msg>>, bad: Vec<(usize, Bad)> }
    impl Net for Mem {
        fn call(&self, i: usize, m: &Msg) -> Option<Msg> {
            let m = Msg::parse(&m.encode())?;
            self.seen.lock().unwrap().push(m.clone());
            let a = Msg::parse(&Relay::serve(&self.r[i], &m).encode())?;
            let (nonce, part) = (m.head.starts_with("NONCE"), m.head.starts_with("SEAL"));
            match self.bad.iter().find(|b| b.0 == i).map(|b| b.1) {
                Some(Bad::Silent) if nonce => None,
                Some(Bad::Late) if part => None,
                Some(Bad::Refuse) if part => Some(Msg::new("404 NOT_CERTIFIED")),
                // on the curve but of small order: if unnoticed, honest relays would refuse and look guilty
                Some(Bad::Order) if nonce => Some(a.with("r", frs(&[Fr::zero(), -Fr::from(1u64), Fr::zero(), -Fr::from(1u64)]))),
                Some(Bad::Zero) if nonce => Some(a.with("r", frs(&[Fr::zero(), Fr::from(1u64), Fr::zero(), Fr::from(1u64)]))),
                Some(Bad::Part) if part => Some(a.with("part", hex_scalar(Scalar::from(7u64)))),
                _ => Some(a),
            }
        }
    }
    fn mem(p: &Params) -> Mem { Mem { r: (0..p.n).map(|i| Mutex::new(Relay::new(i, key(i), p.clone()))).collect(), seen: Default::default(), bad: vec![] } }
    fn heads(e: Fail) -> String { e.0.iter().map(|m| m.head.clone()).collect::<Vec<_>>().join(";") }

    /// Paying from a reservation, spending received money again, and collecting: the first two look at no list and there is no root in the messages.
    #[test]
    fn money_moves_without_lists() {
        let (mut a, mut b, mut c) = (Client::new(1000), Client::join(), Client::join());
        a.geo = true;
        let p = params(4, 1, 3, true, &[&a]);
        let net = mem(&p);
        a.reserve(&net, &p, p.all()).unwrap();
        assert_eq!((a.seals.len(), a.seal_up(&net, &p).unwrap()), (1, 0)); // the signature came with the reservation
        a.seals.clear();
        assert_eq!(a.seal_up(&net, &p).unwrap(), 1);
        let bill = b.invoice_in(&p, p.all()).unwrap();
        let (ri, i) = a.slot_for(20).unwrap();
        let slip = a.pay(&net, &p, ri, i, &bill, 20, &[], &mut || ()).unwrap();
        assert_eq!(b.accept(&net, &p, &slip).unwrap(), 20);
        let leaf = b.inbox[0].1;
        let to = c.invoice_in(&p, p.all()).unwrap();
        // nothing is spent without a signature, and it does not silently fall back to the list
        assert_eq!(b.seals.len(), 1);
        b.seals.clear();
        b.clone().seal_up(&mem(&p), &p).unwrap(); // with the certificate at hand: relays that never saw it get the certificate first
        let mut x = b.clone();
        x.pool.clear();
        x.seal_up(&mem(&p), &p).unwrap_err();
        b.hurry(leaf);
        assert!(heads(b.pass(&net, &p, leaf, &to, 15, &[], &mut || ()).unwrap_err()).contains("NOT_SEALED"));
        assert_eq!(b.seal_up(&net, &p).unwrap(), 1);
        let slip = b.pass(&net, &p, leaf, &to, 15, &[], &mut || ()).unwrap();
        assert_eq!(c.accept(&net, &p, &slip).unwrap(), 15);
        let seen = net.seen.lock().unwrap();
        let sent: Vec<_> = seen.iter().filter(|m| m.head.starts_with("SPEND") || m.head.starts_with("PASS")).collect();
        assert!(sent.len() >= 8 && sent.iter().all(|m| ["acc", "rcom", "com", "rfresh", "fresh"].iter().all(|f| m.get(f).is_err())));
        assert!(!seen.iter().any(|m| m.head.starts_with("PUBLISH") || m.head.starts_with("FEED") || m.head.starts_with("SET")));
        // no public field of the proof contains the leaf or the signature
        for m in sent { for x in [fr(a.resv[0].r), fr(leaf)] { assert!(!m.encode().contains(&x)); } }
    }

    /// Malicious relays cannot collect signatures for a leaf without a certificate; honest relays refuse. A proof made with another ring's signature is refused.
    #[test]
    fn uncertified_leaves_get_no_seal() {
        let mut a = Client::new(1000);
        let p = params(7, 2, 5, true, &[&a]);
        let net = mem(&p);
        for i in 0..2 { net.r[i].lock().unwrap().evil = true; }
        let s = p.seals.clone().unwrap();
        for k in [RESERVED, CLOSED] { assert!(heads(joint_seal(&net, &p, &s, k, rnd()).unwrap_err()).contains("NOT_CERTIFIED")); }
        a.reserve(&net, &p, p.all()).unwrap();
        let leaf = a.resv[0].r;
        assert!(s.ring.verify(&joint_seal(&net, &p, &s, RESERVED, leaf).unwrap(), message(RESERVED, leaf)));
        assert!(joint_seal(&net, &p, &s, CLOSED, leaf).is_err()); // a reservation does not stand in for a payment
        assert!(joint_seal(&net, &p, &s, ROOTS, leaf).is_err());
        // an attacker signs for itself with its own ring
        let own: Vec<_> = (0..7).map(|i| Key::new(&[99, i])).collect();
        let fake = Arc::new(Seals::new(Ring::new(own.iter().map(|k| k.a).collect(), 3).unwrap()));
        let mut q = p.clone();
        q.seals = Some(fake.clone());
        a.seal_up(&net, &p).unwrap();
        let mut thief = a.clone();
        thief.seals.insert(fr(leaf), seal(&own, &fake.ring, &[0, 1, 2], message(RESERVED, leaf)).unwrap());
        thief.seal_up(&net, &q).unwrap(); // swaps the ring, the signature is already there
        assert!(heads(thief.spend(&net, &q, 0, 0, "x", &[], &mut || ()).err().unwrap()).contains("INVALID_PROOF"));
        a.spend(&net, &p, 0, 0, "x", &[], &mut || ()).unwrap();
        // a network with lists does not recognise a list-free request
        let old = params(7, 2, 5, false, &[]);
        assert!(heads(a.spend(&mem(&old), &old, 0, 1, "y", &[], &mut || ()).err().unwrap()).contains("MISSING acc"));
    }

    /// However `f` relays misbehave, the signature is obtained and no honest relay is eliminated.
    #[test]
    fn faulty_relays_cannot_stop_or_frame() {
        let mut a = Client::new(1000);
        let p = params(7, 2, 5, true, &[&a]);
        let mut net = mem(&p);
        a.reserve(&net, &p, p.all()).unwrap();
        let (s, leaf) = (p.seals.clone().unwrap(), a.resv[0].r);
        for x in [Bad::Silent, Bad::Order, Bad::Zero, Bad::Part, Bad::Late, Bad::Refuse] {
            net.bad = vec![(1, x), (4, x)];
            for _ in 0..4 {
                net.seen.lock().unwrap().clear();
                assert!(s.ring.verify(&joint_seal(&net, &p, &s, RESERVED, leaf).unwrap(), message(RESERVED, leaf)), "{x:?}");
                // at most two elimination rounds: a third would show that an honest one was eliminated
                assert!(net.seen.lock().unwrap().iter().filter(|m| m.head.starts_with("NONCE")).count() <= 9, "{x:?}");
            }
        }
        // someone else's nonce number cannot be used up by guessing; a second use is refused
        net.bad.clear();
        let n = net.call(0, &Msg::new("NONCE x")).unwrap();
        let m = Msg::new("SEAL x").with("kind", "RESERVED").with("leaf", fr(leaf)).with("who", "7").with("r", n.get("r").unwrap());
        assert_eq!(net.call(0, &m.clone().with("id", hex(&[0; 16]))).unwrap().head, "409 NO_NONCE");
        let m = m.with("id", n.get("id").unwrap());
        assert_eq!((net.call(0, &m).unwrap().head, net.call(0, &m).unwrap().head), ("200 OK".into(), "409 NO_NONCE".into()));
    }

    /// The paths with and without a list use the same mark: a right or money cannot be spent twice through both. A reopened relay remembers.
    #[test]
    fn both_paths_share_one_nullifier() {
        let (mut a, mut b) = (Client::new(1000), Client::join());
        let p = params(4, 1, 3, true, &[&a]);
        let d = std::env::temp_dir().join(format!("zkp-attest-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir(&d).unwrap();
        let open = || Mem { r: (0..4).map(|i| Mutex::new(Relay::open(i, key(i), p.clone(), &d.join(i.to_string())).unwrap())).collect(), seen: Default::default(), bad: vec![] };
        let net = open();
        let old = Params { seals: None, ..p.clone() }; // the same network, a client using the path with a list
        let r = a.reserve(&net, &old, p.all()).unwrap();
        let mut listed = a.clone();
        a.seal_up(&net, &p).unwrap();
        a.spend(&net, &p, 0, 0, "one", &[], &mut || ()).unwrap();
        assert!(heads(listed.spend(&net, &old, 0, 0, "two", &[r], &mut || ()).err().unwrap()).contains("STATE_FORKED"));
        listed.spend(&net, &old, 0, 1, "two", &[r], &mut || ()).unwrap();
        assert!(heads(a.spend(&net, &p, 0, 1, "one", &[], &mut || ()).err().unwrap()).contains("STATE_FORKED"));
        let bill = b.invoice_in(&p, p.all()).unwrap();
        let slip = a.pay(&net, &p, 0, 2, &bill, 1, &[], &mut || ()).unwrap();
        b.accept(&net, &old, &slip).unwrap();
        let leaf = b.inbox[0].1;
        let mut twin = b.clone();
        b.seal_up(&net, &p).unwrap();
        b.hurry(leaf);
        b.pass(&net, &p, leaf, &Client::join().invoice_in(&p, p.all()).unwrap(), 1, &[], &mut || ()).unwrap();
        drop(net);
        let net = open(); // from the log
        twin.hurry(leaf);
        let to = Client::join().invoice_in(&p, p.all()).unwrap();
        assert!(heads(twin.pass(&net, &old, leaf, &to, 1, &[leaf], &mut || ()).unwrap_err()).contains("STATE_FORKED"));
        a.resv[0].slots[0].used = false;
        assert!(heads(a.spend(&net, &p, 0, 0, "three", &[], &mut || ()).err().unwrap()).contains("STATE_FORKED"));
        a.seals.clear(); // a lost signature is obtained again; the relay knows the certificate from its log
        assert_eq!(a.seal_up(&net, &p).unwrap(), 1);
        a.spend(&net, &p, 0, 3, "three", &[], &mut || ()).unwrap();
        // the signature of an expired reservation is of no use
        for r in &net.r { r.lock().unwrap().advance(LIFE + 1); }
        a.sync(&net, &p).unwrap();
        assert!(a.spend(&net, &p, 0, 4, "last", &[], &mut || ()).is_err());
        let _ = std::fs::remove_dir_all(&d);
    }

    fn count(net: &Mem, verb: &str) -> usize { net.seen.lock().unwrap().iter().filter(|m| m.head.starts_with(verb)).count() }
    /// Open, spend, burn, close, collect: with both kinds of closing no list is looked at and money is conserved.
    #[test]
    fn whole_account_lives_without_lists() {
        for (n, q) in [(4, 3), (10, 3)] { // K = 1: a batch leaf; K = 4: a leaf per slot
            let (mut a, mut b) = (Client::new(1000), Client::join());
            let p = Params { fee: 1, ..params(n, 1, q, true, &[&a]) };
            let net = mem(&p);
            let k = p.k(n);
            a.reserve(&net, &p, p.all()).unwrap();
            assert_eq!(a.b, 1000 - 8 * k);
            let mut paid = 0;
            for i in 0..2 {
                if k == 1 {
                    let bill = b.invoice_in(&p, p.all()).unwrap();
                    let slip = a.pay(&net, &p, 0, i, &bill, 1, &[], &mut || ()).unwrap();
                    paid += b.accept(&net, &p, &slip).unwrap();
                } else {
                    let d = a.spend(&net, &p, 0, i, &format!("job{i}"), &[], &mut || ()).unwrap();
                    a.finalize(&net, &p, &d).unwrap();
                }
            }
            net.seen.lock().unwrap().clear();
            assert_eq!(a.close(&net, &p, 0, &[]).len(), if k == 1 { 1 } else { 8 });
            // signatures requested after a burn: the batch leaf, or all approved leaves
            let asked: std::collections::HashSet<_> = net.seen.lock().unwrap().iter().filter(|m| m.head.starts_with("SEAL")).map(|m| m.get("leaf").unwrap().to_string()).collect();
            assert_eq!(asked.len(), if k == 1 { 1 } else { 8 }, "padding must be requested too");
            // no refund without the closing signature
            let mut c = a.clone();
            c.seals.retain(|l, _| *l == fr(a.resv[0].r));
            if k == 1 { assert!(heads(c.settle(&net, &p, 0, &[], &[]).unwrap_err()).contains("NOT_SEALED")); }
            assert!(c.pending.is_none());
            // a step that opens no reservation asks for a signature on its leaf too
            net.seen.lock().unwrap().clear();
            let back = a.settle(&net, &p, 0, &[], &[]).unwrap();
            assert_eq!(count(&net, "SEAL"), 2);
            assert_eq!((back, a.b), (6 * k + 2 * (k - 1), 1000 - 2));
            assert!(a.settle(&net, &p, 0, &[], &[]).is_err());
            if k == 1 {
                assert_eq!(b.claim(&net, &p, &[]).unwrap(), paid - p.fee.min(paid));
            }
            // a beat: opens a new one, then closes it and takes the refund
            a.beat(&net, &p, p.all(), &[], &[]).unwrap().unwrap();
            a.close(&net, &p, 1, &[]);
            a.beat(&net, &p, 0, &[], &[]).unwrap();
            assert_eq!((a.resv[1].done, a.b), (true, 998));
            let seen = net.seen.lock().unwrap();
            assert!(!seen.iter().any(|m| ["PUBLISH", "FEED", "SET", "LIST"].iter().any(|v| m.head.starts_with(v))));
            assert!(seen.iter().all(|m| ["acc", "rcom", "com", "rfresh", "fresh"].iter().all(|f| m.get(f).is_err())));
        }
    }

    /// A relay checks the proof of every step: a well-formed proof of another statement is refused and the state does not change.
    #[test]
    fn relays_check_every_sealed_step() {
        struct Forge<'a>(&'a Mem, String, Mutex<Vec<String>>);
        impl Net for Forge<'_> {
            fn call(&self, i: usize, m: &Msg) -> Option<Msg> {
                if !["BURN", "ROLL", "CLAIM"].iter().any(|v| m.head.starts_with(v)) { return self.0.call(i, m); }
                let a = self.0.call(i, &m.clone().with("proof", self.1.clone()))?;
                self.2.lock().unwrap().push(a.head.clone());
                Some(a)
            }
        }
        let (mut a, mut b) = (Client::new(1000), Client::join());
        let p = Params { fee: 1, ..params(4, 1, 3, true, &[&a]) };
        let net = mem(&p);
        a.reserve(&net, &p, p.all()).unwrap();
        let bill = b.invoice_in(&p, p.all()).unwrap();
        let slip = a.pay(&net, &p, 0, 0, &bill, 1, &[], &mut || ()).unwrap();
        b.accept(&net, &p, &slip).unwrap();
        let other = net.seen.lock().unwrap().iter().find(|m| m.head.starts_with("SPEND")).unwrap().get("proof").unwrap().to_string();
        let f = Forge(&net, other, Default::default());
        let all_bad = |f: &Forge| { let v = std::mem::take(&mut *f.2.lock().unwrap()); assert!(!v.is_empty() && v.iter().all(|h| h == "403 INVALID_PROOF"), "{v:?}"); };
        assert!(a.clone().close(&f, &p, 0, &[]).is_empty());
        all_bad(&f);
        assert!(a.clone().roll(&f, &p, None, 0, &[], &[]).is_err());
        all_bad(&f);
        assert!(b.clone().claim(&f, &p, &[]).is_err());
        all_bad(&f);
        a.close(&net, &p, 0, &[]);
        a.settle(&net, &p, 0, &[], &[]).unwrap();
        b.claim(&net, &p, &[]).unwrap();
    }

    /// Relays that refuse to sign cannot learn from what the client does next which leaf was padding.
    #[test]
    fn refused_seals_do_not_reveal_padding() {
        /// a network that does not sign the leaf `deny`
        struct Deny<'a>(&'a Mem, Mutex<Box<dyn FnMut(&Msg) -> bool + Send + 'a>>);
        impl Net for Deny<'_> { fn call(&self, i: usize, m: &Msg) -> Option<Msg> { if m.head.starts_with("SEAL") && (self.1.lock().unwrap())(m) { return None; } self.0.call(i, m) } }
        let leaves = |net: &Mem| { let mut v: Vec<String> = net.seen.lock().unwrap().iter().filter(|m| m.head.starts_with("SEAL")).map(|m| m.get("leaf").unwrap().to_string()).collect(); v.sort(); v.dedup(); v };
        let mut a = Client::new(1000);
        let p = params(10, 1, 3, true, &[&a]);
        let net = mem(&p);
        a.reserve(&net, &p, p.all()).unwrap();
        // 0: spent and final; in the burn it is padding. The others are real.
        let d = a.spend(&net, &p, 0, 0, "job", &[], &mut || ()).unwrap();
        a.finalize(&net, &p, &d).unwrap();
        for j in [0, 1] {
            let mut x = a.clone();
            let z = if j == 0 { zk::dummy(x.sk, x.resv[0].r, 0) } else { zk::nullifier(x.sk, x.resv[0].r, j) };
            let no = fr(zk::closed(z, true));
            let deny = Deny(&net, Mutex::new(Box::new({ let no = no.clone(); move |m| m.get("leaf") == Ok(&no) })));
            assert_eq!(x.close(&deny, &p, 0, &[]).len(), 8);
            // in both cases it cannot close, on reopening only the refused one is requested again, then it closes
            assert!(heads(x.settle(&deny, &p, 0, &[], &[]).unwrap_err()).contains("NOT_SEALED"), "{j}");
            let mut x = Client::from_bytes(&x.bytes()).unwrap();
            net.seen.lock().unwrap().clear();
            assert_eq!(x.seal_up(&net, &p).unwrap(), 1, "{j}");
            assert_eq!(leaves(&net), [no]);
            let mut y = x.clone();
            assert_eq!(y.seal_up(&net, &p).unwrap(), 0);
            // the same account cannot take different steps in two branches: only whether it can be prepared is checked
            struct Nowhere;
            impl Net for Nowhere { fn call(&self, _: usize, _: &Msg) -> Option<Msg> { None } }
            let _ = y.settle(&Nowhere, &p, 0, &[], &[]);
            assert!(y.pending.is_some(), "{j}");
        }
        // a step that opens a reservation and one that does not: the refused leaf is requested again in both
        for zone in [p.all(), 0] {
            let deny = Deny(&net, Mutex::new(Box::new(|_| true)));
            let (_, r) = a.roll(&deny, &p, None, zone, &[], &[]).unwrap();
            net.seen.lock().unwrap().clear();
            assert_eq!(a.seal_up(&net, &p).unwrap(), 1, "{zone}");
            assert_eq!(leaves(&net), [fr(r)]);
        }
    }

    /// Even if the amount equals the value of the right the payer sends the same messages; the receiver does not accept a zero amount, the payer does not count it as money.
    #[test]
    fn exact_payments_look_like_any_other() {
        let mut shapes = vec![];
        for amount in [8, 5] {
            let (mut a, mut b) = (Client::new(1000), Client::join());
            a.unit = 8;
            let p = params(4, 1, 3, true, &[&a]);
            let net = mem(&p);
            a.reserve(&net, &p, p.all()).unwrap();
            let bill = b.invoice_in(&p, p.all()).unwrap();
            net.seen.lock().unwrap().clear();
            let slip = a.pay(&net, &p, 0, 0, &bill, amount, &[], &mut || ()).unwrap();
            assert_eq!((a.inbox.len(), a.owed.len()), ((amount < 8) as usize, 0));
            let mut v: Vec<_> = net.seen.lock().unwrap().iter().map(|m| (m.head.clone(), m.f.keys().cloned().collect::<Vec<_>>())).collect();
            v.sort();
            assert!(v.iter().any(|m| m.0.starts_with("SEAL")) && v.iter().any(|m| m.0.starts_with("CERT")));
            // a repeated payment asks for no new signature
            net.seen.lock().unwrap().clear();
            a.pay(&net, &p, 0, 0, &bill, amount, &[], &mut || ()).unwrap();
            assert_eq!(count(&net, "SEAL"), 0);
            assert_eq!(b.accept(&net, &p, &slip).unwrap(), amount);
            shapes.push(v);
        }
        assert_eq!(shapes[0], shapes[1]);
    }

    /// A stamp moves one request ahead: the same `NONCE`, a refused `CERT`, or a request with only the event changed cannot get in line a second time with it. A new stamp works.
    #[test]
    fn a_stamp_jumps_the_queue_once() {
        use zkproto::gate::*;
        let mut a = Client::new(1000);
        let p = params(4, 1, 3, true, &[&a]);
        let net = mem(&p);
        let r = a.reserve(&net, &p, p.all()).unwrap();
        let g = Arc::new(Gate::new(2));
        net.r[0].lock().unwrap().gate = g.clone();
        let _full = g.enter(0).unwrap(); // the remaining place is only for stamped requests
        let say = |m: &Msg| Relay::serve(&net.r[0], m).head;
        let busy = format!("503 BUSY {WORK}");
        let nonce = Msg::new("NONCE zkp://net/seal");
        let seal = Msg::new("SEAL zkp://net/seal").with("kind", "RESERVED").with("leaf", "1".repeat(64));
        let cert = Msg::new("CERT zkp://net/pool").with("kind", "FINAL").with("nf", fr(rnd())).with("x", fr(rnd())).with("zone", "15").with("cert", "0:00");
        let set = Msg::new("SET zkp://net/set").with("kind", "RESERVED").with("leaves", fr(r));
        for m in [nonce.clone(), seal, cert, set] {
            assert_eq!(say(&m), busy);
            for _ in 0..2 {
                let s = stamp(m.clone(), WORK);
                assert_ne!(say(&s), busy, "{}", m.head);
                assert_eq!(say(&s), busy, "{}", m.head);
                let w = s.get("work").unwrap().to_uppercase();
                assert_eq!(say(&s.clone().with("work", w)), busy); // another spelling is the same stamp
                assert_eq!(say(&s.with("event", "x")), busy); // the event does not enter the stamp
            }
        }
        // the client solves a new stamp by itself
        let direct = Relays(&net);
        assert!(ask(&direct, 0, &nonce).unwrap().head.starts_with("200"));
        // memory is bounded; past the limit the oldest is forgotten
        let v: Vec<_> = (0..3).map(|_| stamp(nonce.clone(), WORK)).collect();
        let h = Gate::new(1);
        for m in &v { assert!(h.once_within(m, 2) >= WORK); }
        assert_eq!((h.once_within(&v[1], 2), h.once_within(&v[2], 2)), (0, 0));
        assert!(h.once_within(&v[0], 2) >= WORK);
    }
    /// Payments of the list-free path are checked together at a full gate too; a bad proof fails only its own request.
    #[test]
    fn waiting_spends_are_checked_together() {
        use zkproto::gate::*;
        let mut a = Client::new(1000);
        let p = params(4, 1, 3, true, &[&a]);
        let net = mem(&p);
        a.reserve(&net, &p, p.all()).unwrap();
        let g = Arc::new(Gate::new(1));
        net.r[0].lock().unwrap().gate = g.clone();
        let mut ms: Vec<_> = (0..5).map(|i| a.spend_msg(0, i, "event", &[]).unwrap().0).collect();
        let other = ms[4].get("proof").unwrap().to_string();
        ms.push(ms[3].clone().with("event", "another").with("proof", other));
        let ms: Vec<_> = ms.into_iter().map(|m| stamp(m, WORK)).collect();
        let full = g.enter(WORK).unwrap();
        let heads: Vec<_> = std::thread::scope(|s| {
            let hs: Vec<_> = ms.iter().map(|m| { let r = &net.r[0]; s.spawn(move || Relay::serve(r, m).head) }).collect();
            let t = std::time::Instant::now();
            while g.line.waiting() < ms.len() { assert!(t.elapsed().as_secs() < 4); std::thread::sleep(std::time::Duration::from_millis(1)); }
            drop(full);
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        assert_eq!(heads[..5], vec!["200 ACK"; 5]);
        assert!(heads[5].starts_with("403"), "{}", heads[5]);
        assert_eq!(*g.line.made.lock().unwrap(), (1, 6));
    }
    struct Relays<'a>(&'a Mem);
    impl Net for Relays<'_> { fn call(&self, i: usize, m: &Msg) -> Option<Msg> { Some(Relay::serve(&self.0.r[i], m)) } }

    /// A relay does not check the certificates in its own log again at startup (so startup is short), and always checks those from the network.
    #[test]
    fn a_relay_trusts_its_own_log_but_not_the_network() {
        use ed25519_dalek::Signer;
        let p = params(4, 1, 3, true, &[]);
        let path = std::env::temp_dir().join(format!("zkp-own-{}", std::process::id()));
        let (nf, x) = (rnd(), rnd());
        let sig: Vec<_> = (0..3).map(|i| (i, hex(&key(i).sign(spend_stmt(&fr(nf), &fr(x), 15).as_bytes()).to_bytes()))).collect();
        let m = |nf: Fr, c: &str| Msg::new("CERT zkp://net/pool").with("kind", "FINAL").with("nf", fr(nf)).with("x", fr(x)).with("zone", "15").with("cert", c);
        let has = |r: &Mutex<Relay>, nf: Fr| Relay::serve(r, &Msg::new("SEAL x").with("kind", "CLOSED").with("leaf", fr(zk::closed(nf, false)))).head;
        let (good, bad) = (cert(&sig), cert(&sig.iter().map(|s| (s.0, "00".repeat(64))).collect::<Vec<_>>()));
        let r = Mutex::new(Relay::open(0, key(0), p.clone(), &path).unwrap());
        assert_eq!(Relay::serve(&r, &m(nf, &good)).head, "200 OK");
        drop(r);
        let t = zkproto::chain::read(&path).unwrap().text; // the hashes are removed: this only tests that the signature check is skipped
        assert!(t.contains(&good));
        std::fs::write(&path, t.replace(&good, &bad)).unwrap();
        let r = Mutex::new(Relay::open(0, key(0), p.clone(), &path).unwrap());
        assert_eq!(has(&r, nf), "400 MISSING id"); // the leaf is known
        let other = rnd();
        for c in [&good, &bad] {
            assert_eq!(Relay::serve(&r, &m(other, c)).head, "403 BAD_CERT");
            assert_eq!(r.lock().unwrap().handle(&m(other, c)).head, "403 BAD_CERT");
        }
        assert_eq!(has(&r, other), "404 NOT_CERTIFIED");
        drop(r);
        for e in std::fs::read_dir(std::env::temp_dir()).unwrap().flatten() { if e.file_name().to_string_lossy().starts_with(&*path.file_name().unwrap().to_string_lossy()) { std::fs::remove_file(e.path()).unwrap(); } }
    }

    /// A network working only with signatures: the whole way of money works, the relay keeps no lists or certificate texts, and requests tied to a list are refused.
    #[test]
    fn a_seal_only_network_keeps_no_lists() {
        let (mut a, mut b) = (Client::new(1000), Client::join());
        a.unit = 8;
        let mut p = params(4, 1, 3, true, &[&a]);
        p.seals = Some(Arc::new(Seals::only(p.seals.as_ref().unwrap().ring.clone())));
        let path = std::env::temp_dir().join(format!("zkp-only-{}", std::process::id()));
        let mut net = mem(&p);
        net.r[0] = Mutex::new(Relay::open(0, key(0), p.clone(), &path).unwrap());
        a.reserve(&net, &p, p.all()).unwrap();
        let bill = b.invoice_in(&p, p.all()).unwrap();
        let slip = a.pay(&net, &p, 0, 0, &bill, 5, &[], &mut || ()).unwrap();
        assert_eq!(b.accept(&net, &p, &slip).unwrap(), 5);
        let leaves: Vec<_> = b.inbox.iter().chain(&a.inbox).map(|x| (CLOSED, x.1)).chain([(RESERVED, a.resv[0].r)]).collect();
        assert_eq!(leaves.len(), 3);
        let knows = |r: &Mutex<Relay>| leaves.iter().all(|(k, l)| Relay::serve(r, &Msg::new("SEAL x").with("kind", ["RESERVED", "CLOSED"][*k as usize]).with("leaf", fr(*l))).head == "400 MISSING id");
        assert!(knows(&net.r[0]) && net.r.iter().all(|r| r.lock().unwrap().stored().0 == 0));
        let e = fr(zk::empty_root());
        let z = fr(rnd());
        let old = [
            Msg::new("SET x").with("kind", "RESERVED").with("leaves", fr(a.resv[0].r)), Msg::new("PUBLISH x").with("kind", "RESERVED"), Msg::new("FEED x").with("kind", "RESERVED").with("form", "CERTS").with("from", "0"),
            Msg::new("HEAD x").with("pub", "0").with("kind", "RESERVED").with("gen", "0").with("count", "1").with("root", &z).with("pubsig", "00"),
            // the old proof path: not accepted even against an empty list
            Msg::new("SPEND x").with("nf", &z).with("vc", &z).with("event", "x").with("zone", "15").with("now", "0").with("acc", &e).with("rcom", &z).with("key", &z).with("evsig", "00").with("proof", "00").with("rfresh", "00"),
        ];
        for m in &old { for a in [Relay::serve(&net.r[1], m), net.r[1].lock().unwrap().handle(m)] { assert_eq!(a.head, "405 NO_LISTS", "{}", m.head); } }
        // on closing and reopening the certificate text leaves the log too, what is known stays; a second opening is the same
        net.r[0] = Mutex::new(Relay::new(0, key(0), p.clone()));
        assert!(std::fs::read_to_string(&path).unwrap().contains("CERT "));
        for _ in 0..2 {
            let r = Mutex::new(Relay::open(0, key(0), p.clone(), &path).unwrap());
            assert!(knows(&r));
            assert!(!std::fs::read_to_string(&path).unwrap().contains("CERT "));
        }
        for e in std::fs::read_dir(std::env::temp_dir()).unwrap().flatten() { if e.file_name().to_string_lossy().starts_with(&*path.file_name().unwrap().to_string_lossy()) { std::fs::remove_file(e.path()).unwrap(); } }
    }
    /// Certificates are stored compactly; `FEED` returns the original text byte for byte.
    #[test]
    fn packed_text_comes_back_unchanged() {
        use rand::Rng;
        let mut g = rand::thread_rng();
        for i in 0..3000 {
            let mut t = String::new();
            for _ in 0..g.gen_range(0..6) { match g.gen_range(0..5) {
                0 => t += &hex(&(0..g.gen_range(0..200)).map(|_| g.gen()).collect::<Vec<u8>>()),
                1 => t += &hex(&[g.gen::<u8>(); 20]).to_uppercase(),
                2 => t.extend((0..g.gen_range(0..40)).map(|_| "0123456789abcdefABF:,\n +ñé".chars().nth(g.gen_range(0..26)).unwrap())),
                3 => t += "f",
                _ => t += "\nsig: ",
            } }
            let b = pack(&t);
            assert_eq!(unpack(&b), t, "{i}");
        }
        let c = Msg::new("CERT x").with("nf", fr(rnd())).with("cert", hex(&[7; 300])).encode();
        assert!(pack(&c).len() * 10 < c.len() * 6);
        assert!(unhex("+f").is_none() && unhex("é").is_none() && unhex("0").is_none() && unhex("fF") == Some(vec![255]));
    }

    /// An unfinished step is proven again in the new epoch; a wallet that lost its signatures does not ruin the old step.
    #[test]
    fn interrupted_sealed_steps_resume() {
        let mut a = Client::new(1000);
        let p = params(4, 1, 3, true, &[&a]);
        let net = mem(&p);
        a.reserve(&net, &p, p.all()).unwrap();
        a.close(&net, &p, 0, &[]);
        struct Nowhere;
        impl Net for Nowhere { fn call(&self, _: usize, _: &Msg) -> Option<Msg> { None } }
        assert!(a.settle(&Nowhere, &p, 0, &[], &[]).is_err());
        let first = a.pending.as_ref().unwrap().m.clone();
        let mut lost = Client::from_bytes(&a.bytes()).unwrap();
        assert!(lost.seals.len() == 2 && lost.seals == a.seals);
        lost.seals.clear();
        for _ in 0..2 { for r in &net.r { r.lock().unwrap().advance(1); } }
        let e = net.r[0].lock().unwrap().epoch();
        (a.epoch, lost.epoch) = (e, e);
        let _ = lost.resume(&Nowhere, &p);
        assert_eq!(lost.pending.as_ref().unwrap().m.encode(), first.encode()); // no new proof without signatures
        let _ = a.resume(&Nowhere, &p);
        assert_eq!(a.pending.as_ref().unwrap().m.get("now").unwrap(), &e.to_string()); // with the signature it proves again
        assert_ne!(first.get("now").unwrap(), &e.to_string());
        assert_eq!(lost.seal_up(&net, &p).unwrap(), 2);
        for c in [&mut a, &mut lost] { c.resume(&net, &p).unwrap(); assert_eq!((c.b, c.pending.is_none()), (1000, true)); }
        // an offline stock is list-free too, and the custodian requests the signature of the padding
        let stock = a.stock(&p, 1, p.all(), &[], &[]).unwrap();
        net.seen.lock().unwrap().clear();
        let certs: Vec<_> = stock.iter().map(|x| x.wire.send(&net, &p, &[], &Default::default(), None).unwrap()).collect();
        assert_eq!(count(&net, "SEAL"), 2);
        assert_eq!(a.absorb(&p, &stock, &certs).unwrap(), 2);
    }
}

/// Circuits of account steps and burning: a real closing passes only with a signature of the right kind on the right leaf, a fake one gives no refund.
#[test]
fn steps_need_the_right_seals() {
    use zkproto::zk::{Burn, Claim, Fin, Path, Roll};
    let (k, ring) = ring(4, 2);
    let mk = |kind: u8, l: Fr| seal(&k, &ring, &[1, 3], message(kind, l)).unwrap();
    let (sk, rid, zone, z) = (rnd(), rnd(), 0b1111u64, Fr::zero());
    let r = resv(sk, rid, zone, 5);
    let real = [true, false, true, true, true, true, true, true];
    let (nf, d) = (|i| nullifier(sk, r, i), |i| dummy(sk, r, i));
    let ok = |c: bool, what: &str, got: bool| assert_eq!(c, got, "{what}");

    let burn = Burn { sk, rid, zone, root: z, path: Path::empty(), real, w: 5, now: 0, rs: z };
    for (want, s) in [(true, mk(LOCKED, r)), (false, mk(NOTE, r)), (false, mk(LOCKED, rnd())), (false, blank())] { ok(want, "burn", holds(BurnSealed { s: burn.clone(), seals: vec![s], ring: ring.clone() })); }

    let leaf = batch(&(0..8).map(|i| if real[i] { nf(i) } else { d(i) }).collect::<Vec<_>>());
    let roll = Roll { sk, b: 100, r0: rnd(), r1: rnd(), new_rid: rnd(), new_zone: 0, new_w: 1, new_k: 1, d: 2, f: 1, live: true, rid, zone, w: 5, k: 1, rroot: z, rpath: Path::empty(), root: z, fin: Fin::Batch(real, Path::empty()), rs: z, cs: z, now: 0 };
    assert!(roll.credit() > 0);
    let (a, b) = (mk(LOCKED, r), mk(NOTE, leaf));
    for (want, live, seals) in [(true, true, vec![a.clone(), b.clone()]), (false, true, vec![blank(), b.clone()]), (false, true, vec![a.clone(), blank()]), (false, true, vec![b.clone(), a.clone()]),
        (false, true, vec![a.clone(), mk(LOCKED, leaf)]), (true, false, vec![blank(), blank()])] {
        ok(want, "batch closing", holds(RollSealed { s: Roll { live, ..roll.clone() }, seals, ring: ring.clone() }));
    }
    // a fake closing cannot raise the balance: refunds only with `live`
    ok(true, "refund", Roll { live: false, ..roll.clone() }.credit() == 0);

    let mut fin: Vec<Option<(Path, bool)>> = vec![None; 8];
    (fin[0], fin[5]) = (Some((Path::empty(), true)), Some((Path::empty(), false)));
    let roll = Roll { k: 1, fin: Fin::Slots(fin), ..roll };
    let mut seals = vec![blank(); 9];
    (seals[0], seals[1], seals[6]) = (mk(LOCKED, r), mk(NOTE, closed(nf(0), true)), mk(NOTE, closed(nf(5), false)));
    let slots = |seals: Vec<Seal>| holds(RollSealed { s: roll.clone(), seals, ring: ring.clone() });
    ok(true, "slots", slots(seals.clone()));
    for (i, s) in [(0, blank()), (1, blank()), (6, blank()), (1, mk(NOTE, closed(nf(0), false))), (1, seals[6].clone())] { let mut v = seals.clone(); v[i] = s; ok(false, "slots", slots(v)); }

    let mut pay: Vec<_> = (0..8).map(|i| Note { nf: rnd(), rho: rnd(), a: 7 + i, t: rnd(), path: (i < 3).then(Path::empty) }).collect();
    let claim = |pay: &Vec<Note>, seals: Vec<Seal>| holds(ClaimSealed { s: Claim { sk, b: 1, r0: z, r1: rnd(), open: false, fee: 4, root: z, cs: z, pay: pay.clone() }, seals, ring: ring.clone() });
    let mut seals = vec![blank(); 8];
    for i in 0..3 { seals[i] = mk(NOTE, pay[i].leaf(sk)); }
    ok(true, "collect", claim(&pay, seals.clone()));
    let mut v = seals.clone(); v[2] = mk(LOCKED, pay[2].leaf(sk));
    ok(false, "collect", claim(&pay, v));
    seals.swap(0, 1);
    ok(false, "collect", claim(&pay, seals.clone()));
    seals.swap(0, 1);
    pay[1].a += 1; // the amount is bound to the leaf
    ok(false, "collect", claim(&pay, seals));
}
