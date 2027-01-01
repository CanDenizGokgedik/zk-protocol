use ark_bn254::Fr;
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystem};
use ed25519_dalek::SigningKey;
use std::sync::Mutex;
use zkproto::{client::*, gate::*, relay::*, token, wire::*, zk};

/// A client that does not wait: tests look at the result of a spend, not its timing.
fn client(b: u64) -> Client { let mut c = Client::new(b); c.linger = std::time::Duration::ZERO; c }
fn join() -> Client { let mut c = Client::join(); c.linger = std::time::Duration::ZERO; c }

struct Mem(Vec<Mutex<Relay>>);
impl Net for Mem {
    fn call(&self, i: usize, m: &Msg) -> Option<Msg> {
        let m = Msg::parse(&m.encode())?; // pass through the wire format
        Msg::parse(&Relay::serve(&self.0[i], &m).encode())
    }
}
fn net(n: usize, f: usize, q: usize, cs: &[Client]) -> (Mem, Params) { net_cap(n, f, q, cs, 1 << zk::DEPTH) }
fn net_cap(n: usize, f: usize, q: usize, cs: &[Client], cap: usize) -> (Mem, Params) {
    let sk: Vec<_> = (0..n).map(|i| SigningKey::from_bytes(&[i as u8 + 1; 32])).collect();
    let p = Params { n, f, q, cap, fee: 4, seals: None, tokens: sk.iter().map(token::public).collect(), keys: sk.iter().map(|k| k.verifying_key()).collect(), genesis: cs.iter().map(|c| (c.acct(), c.commitment())).collect() };
    (Mem(sk.into_iter().enumerate().map(|(i, k)| Mutex::new(Relay::new(i, k, p.clone()))).collect()), p)
}
fn set_msg(closed: Kind, leaves: &[Fr]) -> Msg { Set::new(closed, leaves).msgs().pop().unwrap() }
fn heads(e: Fail) -> String { e.0.iter().map(|m| m.head.clone()).collect::<Vec<_>>().join(";") }

#[test]
fn honest_flow_conserves_balance() {
    let (mut a, mut b) = (client(100), client(100));
    let (net, p) = net(10, 1, 3, &[a.clone(), b.clone()]);
    assert_eq!(p.k(p.n), 4);
    let set = [a.reserve(&net, &p, p.all()).unwrap(), b.reserve(&net, &p, p.all()).unwrap()];
    assert_eq!(a.b, 68);
    let d0 = a.spend_to(&net, &p, 0, 0, "one", &set, &[0, 1, 2], &mut || ()).unwrap();
    let d1 = a.spend_to(&net, &p, 0, 1, "two", &set, &[7, 8, 9], &mut || ()).unwrap();
    let mut fin = vec![a.finalize(&net, &p, &d0).unwrap(), a.finalize(&net, &p, &d1).unwrap()];
    fin.extend(a.close(&net, &p, 0, &set));
    assert_eq!(a.settle(&net, &p, 0, &set, &fin).unwrap(), 6 * 4 + 2 * 3);
    assert_eq!(a.b, 98); // exactly two units were spent
    a.reserve(&net, &p, p.all()).unwrap(); // the chain goes on
}

#[test]
fn fork_is_bounded_and_covered() {
    let mut a = client(32);
    let (net, p) = net(10, 1, 3, &[a.clone()]);
    net.0[9].lock().unwrap().evil = true;
    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    // Split 9 honest relays into groups of two; a malicious relay joins all of them.
    let mut d = vec![];
    for g in 0..4 { a.resv[0].slots[0].used = false; d.push(a.spend_to(&net, &p, 0, 0, &format!("copy{g}"), &set, &[2 * g, 2 * g + 1, 9], &mut || ()).unwrap()); }
    assert_eq!(d.len() as u64, p.k(p.n)); // the bound is tight
    a.resv[0].slots[0].used = false;
    let e = a.spend_to(&net, &p, 0, 0, "copy5", &set, &(0..10).collect::<Vec<_>>(), &mut || ());
    assert!(heads(e.err().unwrap()).contains("STATE_FORKED"));
    assert!(a.finalize(&net, &p, &d[0]).is_err()); // a forked slot cannot be finalised
    let mut lie = a.clone();
    lie.resv[0].slots[0].used = false; // "I never spent"
    lie.resv[0].slots[0].closed = None;
    assert_eq!(lie.close(&net, &p, 0, &set).len(), 7); // a forked slot cannot be burned, the others are not affected
    assert!(lie.resv[0].slots[0].closed.is_none());
    let l: Vec<_> = lie.close(&net, &p, 0, &set);
    assert_eq!(lie.settle(&net, &p, 0, &set, &l).unwrap(), 7 * p.k(p.n)); // whoever got K copies paid exactly K units
}

#[test]
fn unspent_claim_after_spend_is_refused_without_ban() {
    let mut a = client(32);
    let (net, p) = net(10, 1, 3, &[a.clone()]);
    net.0[9].lock().unwrap().evil = true;
    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    a.spend_to(&net, &p, 0, 0, "one", &set, &[0, 1, 9], &mut || ()).unwrap();
    a.resv[0].slots[0].used = false;
    let l = a.close(&net, &p, 0, &set);
    assert_eq!(l.len(), 7);
    assert_eq!(a.settle(&net, &p, 0, &set, &l).unwrap(), 7 * p.k(p.n)); // the account does not lock up, only that slot has no refund
}

#[test]
fn spend_after_settle_is_burned() {
    let mut a = client(32);
    let (net, p) = net(4, 1, 3, &[a.clone()]);
    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    let l = a.close(&net, &p, 0, &set);
    assert_eq!(a.settle(&net, &p, 0, &set, &l).unwrap(), p.lock(p.n));
    a.resv[0].slots[0].used = false;
    assert!(heads(a.spend_to(&net, &p, 0, 0, "late", &set, &[0, 1, 2, 3], &mut || ()).err().unwrap()).contains("BURNED"));
}

#[test]
fn account_step_cannot_fork() {
    let mut a = client(100);
    let (net, p) = net(4, 1, 3, &[a.clone()]);
    let mut twin = a.clone(); // two branches from the same state
    a.reserve(&net, &p, p.all()).unwrap();
    assert!(twin.reserve(&net, &p, p.all()).is_err());
}

#[test]
fn tampered_messages_are_rejected() {
    let (mut a, mut b) = (client(32), client(32));
    let (net, p) = net(4, 1, 3, &[a.clone(), b.clone()]);
    let mut set = [a.reserve(&net, &p, p.all()).unwrap(), b.reserve(&net, &p, p.all()).unwrap()];
    set.reverse(); // different from the relay's own order: it does not know the root in advance
    let (m, _, _, sets) = a.spend_msg(0, 0, "event", &set).unwrap();
    let head = |m: &Msg| net.call(0, m).unwrap().head;
    assert_eq!(head(&m), "412 UNKNOWN_ROOT");
    assert!(head(&sets[1].msgs()[0]).starts_with("412 UNKNOWN_LEAF")); // a list root that was not checked
    assert_eq!(head(&set_msg(RESERVED, &set)), "200 OK");
    assert_eq!(head(&sets[1].msgs()[0]), "200 OK");
    assert_eq!(head(&m.clone().with("event", "other")), "403 INVALID_EVENT_SIG");
    let (other, _, _, _) = a.spend_msg(0, 1, "event", &set).unwrap(); // a valid key and signature of another proof
    assert_eq!(head(&m.clone().with("key", other.get("key").unwrap()).with("evsig", other.get("evsig").unwrap())), "403 INVALID_PROOF");
    assert_eq!(head(&m.clone().with("evsig", other.get("evsig").unwrap())), "403 INVALID_EVENT_SIG");
    assert_eq!(head(&m.clone().with("nf", fr(Fr::from(5u64)))), "403 INVALID_PROOF");
    assert!(head(&set_msg(RESERVED, &[Fr::from(5u64)])).starts_with("412 UNKNOWN_LEAF"));
    assert!(head(&set_msg(CLOSED, &set)).starts_with("412 UNKNOWN_LEAF")); // a reservation cannot enter the closing list
    assert_eq!(head(&m.clone().with("proof", "zz")), "400 BAD proof");
    assert_eq!(head(&m.clone().with("rfresh", other.get("rfresh").unwrap())), "403 STALE_ROOT");
    assert_eq!(head(&m.clone().with("rcom", other.get("rcom").unwrap()).with("rfresh", other.get("rfresh").unwrap())), "403 INVALID_PROOF");
    assert_eq!(head(&Msg::new("CERT x").with("kind", "FINAL").with("nf", fr(Fr::from(1u64))).with("x", fr(Fr::from(1u64))).with("zone", "15").with("cert", "0=00,0=00,0=00")), "403 BAD_CERT");
    assert_eq!(head(&m), "200 ACK");
}

fn sat<C: ConstraintSynthesizer<Fr>>(c: C) -> (bool, usize) {
    let cs = ConstraintSystem::<Fr>::new_ref();
    c.generate_constraints(cs.clone()).unwrap();
    (cs.is_satisfied().unwrap(), cs.num_constraints())
}
#[test]
fn circuits_accept_valid_and_reject_cheating() {
    let (sk, z) = (Fr::from(7u64), Fr::from(9u64));
    let (root, path) = zk::tree(&[Fr::from(1u64), zk::resv(sk, z, 5, 1)], Some(1));
    let sp = zk::Spend { sk, rid: z, i: 7, tag: Fr::from(3u64), root, path, zone: 5, w: 1, now: 0, rs: z };
    let (ok, n2) = sat(sp.clone());
    assert!(ok);
    assert!(!sat(zk::Spend { i: 8, ..sp.clone() }).0); // there is no 9th slot
    assert!(!sat(zk::Spend { w: 2, ..sp.clone() }).0); // the value cannot be changed later
    assert!(!sat(zk::Spend { zone: 7, ..sp.clone() }).0); // the zone cannot be changed later
    assert!(!sat(zk::Spend { rid: Fr::from(10u64), ..sp }).0); // a reservation without a certificate
    let (root5, path5) = zk::tree(&[zk::resv(sk, z, 5, 1)], Some(0));
    let bn = zk::Burn { sk, rid: z, zone: 5, root: root5, path: path5, real: [true; zk::SLOTS], w: 1, now: 0, rs: z };
    let (ok, n4) = sat(bn.clone());
    assert!(ok);
    assert!(sat(zk::Burn { real: [false; zk::SLOTS], ..bn.clone() }).0);
    assert!(!sat(zk::Burn { rid: Fr::from(10u64), ..bn }).0);
    let zs: Vec<_> = (0..zk::SLOTS).map(|i| if i == 0 { zk::dummy(sk, zk::resv(sk, z, 5, 1), 0) } else { zk::nullifier(sk, zk::resv(sk, z, 5, 1), i) }).collect();
    let (broot, bpath) = zk::tree(&[zk::batch(&zs)], Some(0));
    let mut real = [true; zk::SLOTS];
    real[0] = false;
    let (rroot, rpath) = zk::tree(&[Fr::from(1u64), zk::resv(sk, z, 5, 1)], Some(1));
    let sb = zk::Roll { now: 0, rs: Fr::from(21u64), cs: Fr::from(22u64), sk, b: 1, r0: z, r1: z, new_rid: Fr::from(11u64), new_zone: 0b11, new_w: 1, new_k: 1, d: 2, f: 1, live: true, rid: z, zone: 5, w: 1, k: 1,
        rroot, rpath, root: broot, fin: zk::Fin::Batch(real, bpath.clone()) };
    let (ok, n5) = sat(sb.clone());
    assert!(ok && sb.credit() == 7); // 1 + 7 - 8 = 0
    assert!(!sat(zk::Roll { fin: zk::Fin::Batch([true; zk::SLOTS], bpath), ..sb.clone() }).0); // padding cannot count as real
    assert!(!sat(zk::Roll { rid: Fr::from(10u64), ..sb.clone() }).0); // a reservation without a certificate cannot be closed
    assert!(!sat(zk::Roll { zone: 7, ..sb.clone() }).0); // the zone, and hence K, cannot be changed
    assert!(!sat(zk::Roll { live: false, ..sb.clone() }).0); // a fake closing gives no refund: the balance does not cover the lock
    assert!(sat(zk::Roll { live: false, rid: Fr::from(10u64), b: 8, root: z, rroot: z, ..sb.clone() }).0); // a fake closing is valid without evidence
    let open = zk::Roll { live: false, b: 40, new_zone: 0x1ff, new_k: 4, ..sb.clone() }; // s = 9, d = 2, f = 1: K = 4
    assert!(sat(open.clone()).0 && open.lock() == 32);
    for k in [0, 1, 3] { assert!(!sat(zk::Roll { new_k: k, ..open.clone() }).0, "missing lock {k}"); }
    assert!(!sat(zk::Roll { b: 31, ..open }).0); // no more than the balance can be locked
    // the value is hidden: 0 would be a free right, a large value would overflow the lock
    for (w, good) in [(0, false), (1, true), (5, true), (1 << 40, true), ((1 << 40) + 1, false)] {
        assert_eq!(sat(zk::Roll { live: false, b: 8 * w.max(1), new_w: w, ..sb.clone() }).0, good, "{w}");
    }
    assert!(!sat(zk::Roll { w: 2, ..sb.clone() }).0); // the refund is computed with the old value
    for k in [2, 0, 64] { assert!(!sat(zk::Roll { k, ..sb.clone() }).0, "excess refund {k}"); } // s = 2: K = 1
    // padding leaf: needs no lock, can be neither spent nor closed
    let fill = zk::Roll { live: false, b: 0, new_zone: 0, ..sb.clone() };
    assert!(sat(fill.clone()).0 && fill.lock() == 0);
    let (froot, fpath) = zk::tree(&[fill.leaf()], Some(0));
    for zone in [0, 1, 5] {
        assert!(!sat(zk::Spend { sk, rid: fill.new_rid, i: 0, tag: z, root: froot, path: fpath.clone(), zone, w: 1, now: 0, rs: z }).0);
        assert!(!sat(zk::Roll { rid: fill.new_rid, zone, rroot: froot, rpath: fpath.clone(), ..sb.clone() }).0);
    }
    let nf = zk::nullifier(sk, zk::resv(sk, z, 5, 1), 2);
    let (root, path) = zk::tree(&[zk::closed(nf, false)], Some(0));
    let mut fin = vec![None; zk::SLOTS];
    fin[2] = Some((path.clone(), false));
    let (rroot, rpath) = zk::tree(&[zk::resv(sk, z, 5, 1)], Some(0));
    let st = zk::Roll { now: 0, rs: z, cs: z, sk, b: 8, r0: z, r1: z, new_rid: z, new_zone: 0, new_w: 1, new_k: 1, d: 1, f: 0, live: true, rid: z, zone: 5, w: 1, k: 2, rroot, rpath, root, fin: zk::Fin::Slots(fin.clone()) };
    let (ok, n3) = sat(st.clone());
    assert!(ok && st.credit() == 1);
    fin[2] = Some((path.clone(), true));
    assert!(!sat(zk::Roll { fin: zk::Fin::Slots(fin.clone()), ..st.clone() }).0); // a spent slot cannot be shown as burned
    fin[2] = None;
    fin[3] = Some((path, false));
    assert!(!sat(zk::Roll { fin: zk::Fin::Slots(fin), ..st }).0); // a refund for a slot that is not final
    println!("number of constraints: spend {n2}, burn {n4}, roll {n3}, roll with a batch leaf {n5}");
}

#[test]
fn small_zone_needs_no_collateral_and_is_final_at_once() {
    let mut a = client(8);
    let (net, p) = net(10, 1, 3, &[a.clone()]);
    net.0[3].lock().unwrap().evil = true;
    let set = [a.reserve(&net, &p, mask(&[0, 1, 2, 3])).unwrap()];
    assert_eq!((p.k(4), p.fin(4), a.b), (1, 3, 0));
    assert!(heads(a.spend_to(&net, &p, 0, 7, "outside", &set, &[4, 5, 6], &mut || ()).err().unwrap()).contains("NOT_IN_ZONE"));
    let d = a.spend_to(&net, &p, 0, 0, "one", &set, &[0, 1, 3], &mut || ()).unwrap();
    a.resv[0].slots[0].used = false;
    assert!(a.spend_to(&net, &p, 0, 0, "two", &set, &[0, 1, 2, 3], &mut || ()).is_err()); // the second copy is refused entirely
    a.finalize(&net, &p, &d).unwrap();
}

#[test]
fn relay_restart_keeps_votes_and_drops_torn_tail() {
    let mut a = client(32);
    let (net, p) = net(4, 1, 3, &[a.clone()]);
    let path = std::env::temp_dir().join(format!("zkproto-{}-{}.log", std::process::id(), a.acct()));
    let key = || SigningKey::from_bytes(&[1; 32]);
    *net.0[0].lock().unwrap() = Relay::open(0, key(), p.clone(), &path).unwrap();
    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    a.spend_to(&net, &p, 0, 0, "one", &set, &[0, 1, 2], &mut || ()).unwrap();
    use std::io::Write;
    std::fs::OpenOptions::new().append(true).open(&path).unwrap().write_all(b"SPEND zkp://half\nnf: 0").unwrap();
    for _ in 0..2 { // twice: a cut tail must not spoil later writes
        *net.0[0].lock().unwrap() = Relay::open(0, key(), p.clone(), &path).unwrap();
        let (m, _, _, sets) = a.spend_msg(0, 0, "two", &set).unwrap();
        for s in &sets { s.upload(&net, &[0]); }
        assert_eq!(net.call(0, &m).unwrap().head, "409 STATE_FORKED");
    }
    // the write was cut in the middle of a letter: earlier votes still hold
    let whole = std::fs::read(&path).unwrap();
    std::fs::write(&path, [&whole[..], b"SPEND zkp://yar\xc4"].concat()).unwrap();
    *net.0[0].lock().unwrap() = Relay::open(0, key(), p.clone(), &path).unwrap();
    assert_eq!(std::fs::read(&path).unwrap(), whole);
    let (m, _, _, sets) = a.spend_msg(0, 0, "two", &set).unwrap();
    for s in &sets { s.upload(&net, &[0]); }
    assert_eq!(net.call(0, &m).unwrap().head, "409 STATE_FORKED");
    // a relay does not open with a log damaged in the middle or unreadable and does not touch the file; treating it as empty would forget the votes
    let mut bad = whole.clone();
    bad[whole.len() / 2] = 0xff;
    std::fs::write(&path, &bad).unwrap();
    assert_eq!(Relay::open(0, key(), p.clone(), &path).err().unwrap().kind(), std::io::ErrorKind::InvalidData);
    assert_eq!(std::fs::read(&path).unwrap(), bad);
    std::fs::remove_file(&path).unwrap();
    std::fs::create_dir(&path).unwrap();
    assert!(Relay::open(0, key(), p.clone(), &path).is_err_and(|e| e.to_string().contains(&*path.to_string_lossy())));
    std::fs::remove_dir(&path).unwrap();
}

#[test]
fn restored_backup_is_harmless() {
    let mut a = client(32);
    let (net, p) = net(4, 1, 3, &[a.clone()]);
    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    a.prepare(0, 0, &set).unwrap();
    let mut old = a.clone(); // a backup, including a prepared proof
    a.spend_to(&net, &p, 0, 0, "one", &set, &[0, 1, 2], &mut || ()).unwrap();
    assert!(old.clone().spend_to(&net, &p, 0, 0, "two", &set, &[1, 2, 3], &mut || ()).is_err()); // an unaware repeat: only a refusal
    let l = old.close(&net, &p, 0, &set); // a client back from a backup does not spend, it only closes
    assert_eq!(l.len(), 7);
    assert_eq!(old.settle(&net, &p, 0, &set, &l).unwrap(), 7);
}

/// Only the relays in the mask `only` can be reached.
struct Flaky<'a> { net: &'a Mem, only: u64 }
impl Net for Flaky<'_> { fn call(&self, i: usize, m: &Msg) -> Option<Msg> { if self.only >> i & 1 == 1 { self.net.call(i, m) } else { None } } }

#[test]
fn interrupted_steps_resume_and_never_lock_the_account() {
    let mut a = client(100);
    let (net, p) = net(7, 2, 5, &[a.clone()]);
    let cut = |only| Flaky { net: &net, only };
    // The opening reaches only 4 relays; the client crashes and returns from its record
    assert!(a.reserve(&cut(0b1111), &p, p.all()).is_err());
    assert!(heads(a.reserve(&net, &p, p.all()).err().unwrap()).contains("PENDING_STEP"));
    let mut a = a.clone();
    a.resume(&cut(0b0011111), &p).unwrap(); // two relays are still down and behind
    assert_eq!((a.seq, a.b), (1, 100 - p.lock(7)));
    let set = [a.resv[0].r];
    // now let those behind return and two others go down: they catch up with the certificates
    for c in a.certs.iter().chain(a.pool.values()) { net.call(5, c); net.call(6, c); }
    assert!(a.close(&cut(0b0000011), &p, 0, &set).is_empty()); // a burn can be left unfinished too
    let l = a.close(&cut(0b1111100), &p, 0, &set);
    assert_eq!(l.len(), 1);
    assert!(a.settle(&cut(0b0000110), &p, 0, &set, &l).is_err());
    a.resume(&cut(0b1111100), &p).unwrap();
    assert_eq!((a.seq, a.b), (2, 100));
    a.reserve(&cut(0b1100111), &p, p.all()).unwrap(); // everything continues where it left off
}

#[test]
fn burn_message_looks_the_same_for_any_number_of_spends() {
    struct Tap<'a>(&'a Mem, Mutex<Vec<Msg>>);
    impl Net for Tap<'_> { fn call(&self, i: usize, m: &Msg) -> Option<Msg> { if i == 0 { self.1.lock().unwrap().push(m.clone()); } self.0.call(i, m) } }
    let mut shapes = vec![];
    for spends in [0, 5] {
        let mut a = client(8);
        let (net, p) = net(4, 1, 3, &[a.clone()]);
        let set = [a.reserve(&net, &p, p.all()).unwrap()];
        let mut seen = vec![];
        for i in 0..spends { let d = a.spend_to(&net, &p, 0, i, &format!("{i}"), &set, &[0, 1, 2], &mut || ()).unwrap(); seen.push(d.m.get("nf").unwrap().to_string()); }
        let tap = Tap(&net, Mutex::new(vec![]));
        let l = a.close(&tap, &p, 0, &set);
        assert_eq!(l.len(), 1); // K=1: a single batch leaf
        assert_eq!(a.settle(&tap, &p, 0, &set, &l).unwrap(), 8 - spends as u64);
        let log = tap.1.into_inner().unwrap();
        assert!(log.iter().all(|m| seen.iter().all(|n| !m.encode().contains(n)))); // no spent nullifier shows up again
        // the form: command, field names and lengths (a root upload may show up the first time)
        shapes.push(log.iter().filter(|m| !m.head.starts_with("SET") ).map(|m| (m.head.clone(), m.f.iter().map(|(k, v)| (k.clone(), if k == "cert" { 0 } else { v.len() })).collect::<Vec<_>>())).collect::<Vec<_>>());
    }
    shapes.iter_mut().for_each(|s| s.dedup());
    assert_eq!(shapes[0], shapes[1]);
}

#[test]
fn prepared_proof_works_after_the_set_grows() {
    let (mut a, mut b) = (client(8), client(8));
    let (net, p) = net(4, 1, 3, &[a.clone(), b.clone()]);
    let old = vec![a.reserve(&net, &p, p.all()).unwrap()];
    a.prepare(0, 0, &old).unwrap();
    let new = vec![old[0], b.reserve(&net, &p, p.all()).unwrap()];
    let d = a.spend_to(&net, &p, 0, 0, "an event known only later", &new, &[0, 1, 2], &mut || ()).unwrap();
    // an unfinished spend is repeated with the same event and cannot be given to another
    assert!(a.spend_to(&net, &p, 0, 1, "half", &new, &[0, 1], &mut || ()).is_err());
    assert!(heads(a.spend_to(&net, &p, 0, 1, "other", &new, &[0, 1, 2], &mut || ()).err().unwrap()).contains("SLOT_USED"));
    a.spend_to(&net, &p, 0, 1, "half", &new, &[0, 1, 2], &mut || ()).unwrap();
    assert_eq!(d.sets[0].leaves, old);
    // a relay in between cannot take the proof and sign another event
    let x = zk::mix(event_x("stolen"), d.m.fr("vc").unwrap());
    let nf = d.m.get("nf").unwrap();
    let k = SigningKey::from_bytes(&[9; 32]);
    use ed25519_dalek::Signer;
    let sig = hex(&k.sign(spend_stmt(nf, &fr(x), p.all()).as_bytes()).to_bytes());
    let stolen = d.m.clone().with("event", "stolen").with("key", hex(k.verifying_key().as_bytes())).with("evsig", sig);
    for s in &d.sets { s.upload(&net, &[3]); }
    assert_eq!(net.call(3, &stolen).unwrap().head, "403 INVALID_PROOF");
}

/// Introduces n fake but certified reservations to a relay.
fn certify(p: &Params, n: u64, mut give: impl FnMut(Msg)) -> Vec<Fr> {
    use ed25519_dalek::Signer;
    (1..=n).map(|i| {
        let (a, r) = (fr(Fr::from(i)), Fr::from(1000 + i));
        let stmt = step_stmt(&a, 1, &a, &fr(r), &a);
        let c: Vec<_> = (0..p.strong()).map(|j| (j, hex(&SigningKey::from_bytes(&[j as u8 + 1; 32]).sign(stmt.as_bytes()).to_bytes()))).collect();
        give(Msg::new("CERT x").with("kind", "ROLL").with("acct", &a).with("seq", "1").with("new", &a).with("r", fr(r)).with("sigma", &a).with("cert", cert(&c)));
        r
    }).collect()
}
#[test]
fn frontier_matches_the_full_tree() {
    let (all, mut f) = ((1..=600u64).map(Fr::from).collect::<Vec<_>>(), zk::Frontier::new());
    for n in 0..=600 {
        if [0, 1, 2, 3, 7, 8, 9, 255, 256, 257, 600].contains(&n) { assert_eq!(f.root(), zk::tree(&all[..n], None).0, "{n}"); }
        if n < 600 { f.push(all[n]); }
    }
}
#[test]
fn full_tree_root_and_capacity() {
    let all: Vec<_> = (1..=1u64 << zk::DEPTH).map(Fr::from).collect();
    let mut f = zk::Frontier::new();
    all.iter().for_each(|l| f.push(*l));
    assert_eq!(f.root(), zk::tree(&all, None).0);
    assert!(std::panic::catch_unwind(move || f.push(Fr::from(1u64))).is_err());
}
#[test]
fn growing_set_uploads_only_the_last_chunk() {
    struct Count<'a>(&'a Mem, Mutex<Vec<String>>);
    impl Net for Count<'_> { fn call(&self, i: usize, m: &Msg) -> Option<Msg> { let a = self.0.call(i, m)?; self.1.lock().unwrap().push(a.head.clone()); Some(a) } }
    let (net, p) = net(4, 1, 3, &[]);
    let mut all = certify(&p, 700, |c| { assert_eq!(net.call(0, &c).unwrap().head, "200 OK"); });
    all.reverse(); // different from the relay's own order: it does not know the root in advance
    let up = |n: usize| { let c = Count(&net, Mutex::new(vec![])); Set::new(RESERVED, &all[..n]).upload(&c, &[0]); c.1.into_inner().unwrap() };
    assert_eq!(up(600), ["412 UNKNOWN_BASE", "412 UNKNOWN_BASE", "200 OK", "200 OK", "200 OK"]);
    assert_eq!(up(700), ["200 OK"]);
    let m = Set::new(RESERVED, &all).msgs().pop().unwrap();
    assert_eq!(net.call(0, &m).unwrap().get("root").unwrap(), fr(zk::tree(&all, None).0));
    let head = |m: Msg| net.call(0, &m).unwrap().head;
    assert_eq!(head(m.clone().with("leaves", frs(&all[..CHUNK + 1]))), "400 TOO_MANY_LEAVES");
    assert_eq!(head(m.clone().with("base", fr(Fr::from(5u64)))), "412 UNKNOWN_BASE");
    assert_eq!(head(m.clone().with("kind", "CLOSED")).split(' ').take(2).collect::<Vec<_>>(), ["412", "UNKNOWN_LEAF"]);
    assert!(head(m.with("leaves", fr(Fr::from(5u64)))).starts_with("412 UNKNOWN_LEAF"));
}
#[test]
fn evicted_roots_are_reloaded_and_the_log_still_replays() {
    let (_, p) = net(4, 1, 3, &[]);
    let path = std::env::temp_dir().join(format!("zkproto-evict-{}", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let open = || Relay::open(0, SigningKey::from_bytes(&[1; 32]), p.clone(), &path).unwrap();
    let mut r = open();
    r.max_roots = 2;
    let all = certify(&p, 4, |c| { r.handle(&c); });
    let r = Mutex::new(r);
    let one = |i: usize| set_msg(RESERVED, &all[i..i + 1]);
    for i in [1, 2, 3, 1] { assert_eq!(Relay::serve(&r, &one(i)).head, "200 OK"); } // 1 was dropped and uploaded again
    let next = |i: usize, l: usize| one(l).with("base", fr(zk::tree(&all[i..i + 1], None).0));
    assert_eq!(Relay::serve(&r, &next(2, 3)).head, "412 UNKNOWN_BASE"); // 2 was dropped
    assert_eq!(Relay::serve(&r, &next(1, 3)).head, "200 OK");
    assert_eq!(Relay::serve(&r, &next(0, 3)).head, "200 OK"); // a root the relay published itself is not pushed out by uploads
    drop(r);
    assert!(!std::fs::read_to_string(&path).unwrap().contains("SET ")); // free uploads do not grow the log
    let mut r = open();
    assert_eq!(r.handle(&next(1, 2)).head, "412 UNKNOWN_BASE"); // uploads are a cache
    assert_eq!(r.handle(&next(0, 2)).head, "200 OK");
    std::fs::remove_file(&path).unwrap();
}

#[test]
fn zone_comes_from_the_shared_menu() {
    let menu = [mask(&[0, 1, 2, 3]), mask(&[2, 3, 4, 5]), mask(&[0, 5])];
    assert_eq!(pick_zone(&menu, &[9., 9., 1., 1., 5., 7.], 3), Some(menu[1])); // the 3rd nearest: 5 against 9
    assert_eq!(pick_zone(&menu, &[1., 2., 3., 90., 80., 1.], 3), Some(menu[0])); // a zone of two relays is not enough for q=3
    assert_eq!(pick_zone(&menu[2..], &[1.; 6], 3), None);
}

#[test]
fn spend_asks_the_whole_zone_but_returns_early_and_hides_who_was_fast() {
    // relay 1 does not answer until the application is told of an approval
    struct Slow<'a>(&'a Mem, Mutex<Vec<usize>>, Mutex<bool>, std::sync::Condvar);
    impl Net for Slow<'_> {
        fn call(&self, i: usize, m: &Msg) -> Option<Msg> {
            if m.head.starts_with("SPEND") {
                self.1.lock().unwrap().push(i);
                if i == 1 && self.3.wait_timeout_while(self.2.lock().unwrap(), std::time::Duration::from_secs(20), |ok| !*ok).unwrap().1.timed_out() { return None; }
            }
            self.0.call(i, m)
        }
    }
    let mut a = client(8);
    let (net, p) = net(10, 1, 3, &[a.clone()]);
    let set = [a.reserve(&net, &p, mask(&[1, 2, 3, 4])).unwrap()];
    // the relays already know the list and its root: a single round trip
    a.prepare(0, 0, &set).unwrap();
    for s in &a.resv[0].slots[0].ready.as_ref().unwrap().sets { s.upload(&net, &[1, 2, 3, 4]); }
    let slow = Slow(&net, Mutex::new(vec![]), Mutex::new(false), std::sync::Condvar::new());
    let mut times = 0;
    let d = a.spend(&slow, &p, 0, 0, "one", &set, &mut || { times += 1; *slow.2.lock().unwrap() = true; slow.3.notify_all(); }).unwrap();
    assert_eq!((times, d.sigs.len(), d.sigs[3].0), (1, 4, 1)); // the notice came with the 3rd approval, and the slow relay was collected later
    let mut asked = slow.1.into_inner().unwrap();
    asked.sort();
    assert_eq!(asked, [1, 2, 3, 4]);
    a.finalize(&net, &p, &d).unwrap();
    let ids: Vec<_> = a.pool.values().find(|c| c.get("kind") == Ok("FINAL")).unwrap().get("cert").unwrap().split(',').map(|c| c.split('=').next().unwrap().to_string()).collect();
    assert_eq!(ids, ["1", "2", "3", "4"]); // the whole zone, in a fixed order
}

/// The game of Theorem 2: u_b spends, everything else is equal. Every value a relay sees is numbered by first appearance;
/// if the numbers are equal in both worlds no equality gives the spender away. `flaky`: relays first refuse every account step.
#[test]
fn transcripts_do_not_depend_on_who_spent() {
    let play = |n: usize, b: usize, flaky: bool| {
        let mut u = [client(100), client(100)];
        let (net, p) = net(n, 1, 3, &u);
        let t = Tape { net: &net, log: Mutex::new(vec![]), flaky, seen: Default::default() };
        let set: Vec<_> = u.iter_mut().map(|c| c.reserve(&t, &p, p.all()).unwrap()).collect();
        let mut fin = vec![];
        for (who, slot, ev) in [(0, 0, "a"), (1, 0, "b"), (b, 1, "asked")] {
            let d = u[who].spend(&t, &p, 0, slot, ev, &set, &mut || ()).unwrap();
            fin.push(u[who].finalize(&t, &p, &d).unwrap());
        }
        for c in &mut u { fin.extend(c.close(&t, &p, 0, &set)); }
        let (own, all) = (u[0].pool.clone(), u[0].pool.clone().into_iter().chain(u[1].pool.clone()).collect::<std::collections::HashMap<_, _>>());
        if flaky { // with an incomplete pool no certificate is sent
            let mut lone = u[0].clone();
            let from = t.log.lock().unwrap().len();
            assert_eq!(heads(lone.settle(&t, &p, 0, &set, &fin).err().unwrap()), "412 INCOMPLETE_POOL");
            assert!(t.log.lock().unwrap()[from..].iter().all(|m| m.get("nf").is_err() && m.get("leaf").is_err()));
            assert!(!own.is_empty());
        }
        for c in &mut u { c.pool = all.clone(); c.settle(&t, &p, 0, &set, &fin).unwrap(); }
        for c in &mut u { c.reserve(&t, &p, p.all()).unwrap(); }
        canon(t.log.into_inner().unwrap())
    };
    std::thread::scope(|s| for (n, flaky) in [(4, false), (4, true), (10, false), (10, true)] {
        let play = &play;
        s.spawn(move || { let (x, y) = (play(n, 0, flaky), play(n, 1, flaky)); assert!(x.len() > 15); assert_eq!(x, y, "n={n} flaky={flaky}"); });
    });
}

#[test]
fn shared_list_flow_without_any_side_channel() {
    let mut u = [client(16), client(16)];
    let (net, p) = net(4, 1, 3, &u);
    let r: Vec<_> = u.iter_mut().map(|c| c.reserve(&net, &p, p.all()).unwrap()).collect();
    let set = u[0].shared_set(&net, &p, RESERVED, &r[..1]).unwrap();
    assert_eq!(set.leaves.len(), 2);
    let d = u[0].spend(&net, &p, 0, 0, "one", &set.leaves, &mut || ()).unwrap();
    let f = u[0].finalize(&net, &p, &d).unwrap();
    for c in &mut u {
        let l = c.close(&net, &p, 0, &set.leaves);
        let s = c.shared_set(&net, &p, CLOSED, &l).unwrap(); // the pool comes from here too
        assert!(s.leaves.contains(&f));
        c.settle(&net, &p, 0, &set.leaves, &s.leaves).unwrap();
    }
    assert_eq!([u[0].b, u[1].b], [15, 16]);
}
#[test]
fn publisher_cannot_give_two_users_different_lists() {
    use ed25519_dalek::Signer;
    // Malicious publisher 0: gives each client a list with genuine leaves in a different order.
    struct Two<'a> { net: &'a Mem, items: Vec<(Fr, Msg)>, drop: Option<Fr> }
    impl Net for Two<'_> {
        fn call(&self, i: usize, m: &Msg) -> Option<Msg> {
            let l: Vec<_> = self.items.iter().filter(|x| Some(x.0) != self.drop).collect();
            let root = fr(zk::tree(&l.iter().map(|x| x.0).collect::<Vec<_>>(), None).0);
            if i == 0 && m.head.starts_with("PUBLISH") {
                let sig = SigningKey::from_bytes(&[1; 32]).sign(head_stmt(0, RESERVED, 0, l.len(), &root).as_bytes());
                return Some(Msg::new("200 ACK").with("gen", "0").with("count", l.len().to_string()).with("root", root).with("sig", hex(&sig.to_bytes())));
            }
            if i == 0 && m.head.starts_with("FEED") {
                let certs = m.get("form").unwrap() == "CERTS";
                return Some(Msg::new("200 OK").with("items", l.iter().map(|x| if certs { hex(x.1.encode().as_bytes()) } else { fr(x.0) }).collect::<Vec<_>>().join(",")));
            }
            self.net.call(i, m)
        }
    }
    let (net, p) = net(4, 1, 3, &[]);
    net.0[0].lock().unwrap().evil = true;
    let mut items = vec![];
    let leaves = certify(&p, 4, |c| { for i in 0..4 { net.call(i, &c); } items.push(c); });
    let mut items: Vec<_> = leaves.iter().copied().zip(items).collect();
    let (mut a, mut b) = (client(0), client(0));
    assert_eq!(a.set_from(&Two { net: &net, items: items.clone(), drop: None }, &p, 0, RESERVED).unwrap().leaves, leaves);
    items.swap(0, 3);
    let e = b.set_from(&Two { net: &net, items: items.clone(), drop: None }, &p, 0, RESERVED);
    assert!(heads(e.err().unwrap()).contains("HEAD_CONFLICT"));
    // Neither a fake certificate nor a leaf unknown to the relays is accepted
    let mut fake = items.clone();
    fake.swap(0, 3); // back to the approved order
    fake[1].1 = fake[1].1.clone().with("r", fr(Fr::from(77u64)));
    assert!(heads(b.set_from(&Two { net: &net, items: fake.clone(), drop: None }, &p, 0, RESERVED).err().unwrap()).contains("BAD_FEED"));
    fake[1].0 = Fr::from(77u64);
    fake.pop(); // another length: this tests the leaf check, not a root conflict
    assert!(heads(b.set_from(&Two { net: &net, items: fake, drop: None }, &p, 0, RESERVED).err().unwrap()).contains("BAD_FEED"));
    // A user left out of a list gets the full list from another publisher
    let cut = Two { net: &net, items, drop: Some(leaves[2]) };
    for _ in 0..8 { let mut c = client(0); assert_eq!(c.shared_set(&cut, &p, RESERVED, &[leaves[2]]).unwrap().leaves, leaves); }
    // An approved list with only the victim in it: if the victim took it, their anonymity would be zero
    let mut all = certify(&p, 9, |_| ());
    all.truncate(8);
    let (net, p) = self::net(4, 1, 3, &[]);
    net.0[0].lock().unwrap().evil = true;
    let mut items = vec![];
    certify(&p, 8, |c| { for i in 0..4 { net.call(i, &c); } items.push(c); });
    let thin = Two { net: &net, items: vec![(all[5], items[5].clone())], drop: None };
    assert_eq!(client(0).set_from(&thin, &p, 0, RESERVED).unwrap().leaves, [all[5]]); // the list is valid by itself
    for _ in 0..12 { assert_eq!(client(0).shared_set(&thin, &p, RESERVED, &[all[5]]).unwrap().leaves, all); }
}
#[test]
fn list_pages_lagging_relays_and_grid() {
    assert_eq!((1..=40).filter(|n| on_grid(*n)).collect::<Vec<_>>(), (1..=16).chain((18..=32).step_by(2)).chain([36, 40]).collect::<Vec<_>>());
    let (net, p) = net(4, 1, 3, &[]);
    let all = certify(&p, 130, |c| { for i in 0..2 { net.call(i, &c); } }); // relays 2 and 3 saw no certificates
    let mut c = client(0);
    assert!(heads(c.set_from(&net, &p, 3, RESERVED).err().unwrap()).contains("EMPTY_LIST"));
    assert_eq!(c.set_from(&net, &p, 0, RESERVED).unwrap().leaves, all[..128]); // 130 is not on the grid
    assert_eq!(c.set_from(&net, &p, 3, RESERVED).unwrap().leaves.len(), 128); // the certificates reached it too
}

#[test]
fn full_lists_roll_over_without_shrinking_the_crowd() {
    let (net, p) = net_cap(4, 1, 3, &[], 16);
    let all = certify(&p, 45, |c| { for i in 0..4 { assert_eq!(net.call(i, &c).unwrap().head, "200 OK"); } });
    // windows: [0,16) [8,24) [16,32) [24,40) [32,45)
    let mut c = client(0);
    let mut crowd = std::collections::HashMap::new();
    for i in 0..45 {
        let s = c.shared_set(&net, &p, RESERVED, &[all[i]]).unwrap();
        let g = (i / 8).min(4);
        assert_eq!(s.leaves, all[8 * g..(8 * g + 16).min(45)], "{i}");
        *crowd.entry(g).or_insert(0) += 1;
    }
    assert!(crowd.values().all(|n| *n >= 8)); // at least cap/2 members choose the same root
    assert!(heads(c.shared_set(&net, &p, RESERVED, &[Fr::from(5u64)]).err().unwrap()).contains("NOT_LISTED"));
}
#[test]
fn rollover_with_lagging_publishers() {
    for ahead in 1..=3 { // `ahead` relays moved to the new window, the others are one certificate behind
        let (net, p) = net_cap(4, 1, 3, &[], 16);
        let mut last = None;
        let all = certify(&p, 24, |c| { if let Some(c) = last.replace(c) { for i in 0..4 { net.call(i, &c); } } });
        for i in 0..ahead { net.call(i, last.as_ref().unwrap()); }
        for i in [9, 17, 22] {
            for _ in 0..4 {
                let s = client(0).shared_set(&net, &p, RESERVED, &[all[i]]).unwrap();
                assert!(s.leaves.len() >= 8 && s.leaves.contains(&all[i]));
            }
        }
    }
}

struct Tape<'a> { net: &'a Mem, log: Mutex<Vec<Msg>>, flaky: bool, seen: Mutex<std::collections::HashSet<(usize, String)>> }
impl Net for Tape<'_> {
    fn call(&self, i: usize, m: &Msg) -> Option<Msg> {
        if i == 0 { self.log.lock().unwrap().push(m.clone()); }
        if self.flaky && m.get("old").is_ok() && self.seen.lock().unwrap().insert((i, m.encode())) { return Some(Msg::new("409 STALE_STATE 0")); }
        self.net.call(i, m)
    }
}
/// Every value a relay sees is numbered by first appearance.
fn canon(log: Vec<Msg>) -> Vec<(String, Vec<(String, Vec<(usize, usize)>)>)> {
    let mut ids = std::collections::HashMap::new();
    log.iter().map(|m| (m.head.clone(), m.f.iter().map(|(k, v)| (k.clone(), v.split([',', '=']).map(|x| {
        let next = ids.len(); (x.len(), *ids.entry(x.to_string()).or_insert(next))
    }).collect::<Vec<_>>())).collect::<Vec<_>>())).collect()
}
/// In both worlds both users burn their slots and do a ROLL; b decides which one really closed.
#[test]
fn roll_hides_who_really_closed() {
    let play = |n: usize, b: usize| {
        let mut u = [client(100), client(100)];
        let (net, p) = net(n, 1, 3, &u);
        let t = Tape { net: &net, log: Mutex::new(vec![]), flaky: false, seen: Default::default() };
        let set: Vec<_> = u.iter_mut().map(|c| c.reserve(&t, &p, p.all()).unwrap()).collect();
        let fin: Vec<_> = u.iter_mut().flat_map(|c| c.close(&t, &p, 0, &set)).collect();
        let k = p.lock(p.n);
        for i in 0..2 {
            let (credit, r) = u[i].roll(&t, &p, (i == b).then_some(0), p.all(), &set, &fin).unwrap();
            assert_eq!((credit, u[i].b, u[i].resv[1].r == r), if i == b { (k, 100 - k, true) } else { (0, 100 - 2 * k, true) });
        }
        assert!(heads(u[b].settle(&net, &p, 0, &set, &fin).err().unwrap()).contains("ALREADY_SETTLED") && u[b].pending.is_none());
        u[b].resv[0].done = false; // a malicious client tries anyway
        // the same reservation cannot be closed twice, while one that closed a fake one can close later
        assert!(heads(u[b].roll(&net, &p, Some(0), 0, &set, &fin).err().unwrap()).contains("ALREADY_SETTLED"));
        assert_eq!(u[1 - b].settle(&net, &p, 0, &set, &fin).unwrap(), k);
        assert_eq!(u[1 - b].b, 100 - k);
        canon(t.log.into_inner().unwrap())
    };
    for n in [4, 10] { let (x, y) = (play(n, 0), play(n, 1)); assert!(x.iter().filter(|m| m.0.starts_with("ROLL")).count() >= 2); assert_eq!(x, y); }
}
/// Showing the same step to two groups of relays with different old reservations: sigma is signed, so no certificate forms.
#[test]
fn one_step_cannot_close_different_reservations_at_different_relays() {
    let mut a = client(100);
    let (net, p) = net(4, 1, 3, &[a.clone()]);
    let set: Vec<_> = (0..2).map(|_| a.reserve(&net, &p, p.all()).unwrap()).collect();
    let fin: Vec<_> = (0..2).flat_map(|i| a.close(&net, &p, i, &set)).collect();
    // The same C1 and the same R: the only visible difference between the two messages is which old reservation was closed.
    let (r1, rid) = (Fr::from(77u64), Fr::from(78u64));
    let m: Vec<_> = (0..2).map(|i| {
        let rv = &a.resv[i];
        let real = rv.batch.unwrap();
        let leaf = zk::batch(&(0..zk::SLOTS).map(|k| zk::nullifier(a.sk, rv.r, k)).collect::<Vec<_>>());
        let (rroot, rpath) = zk::tree(&set, Some(i));
        let (root, path) = zk::tree(&fin, fin.iter().position(|l| *l == leaf));
        let c = zk::Roll { now: 0, sk: a.sk, b: a.b, r0: a.r, r1, new_rid: rid, new_zone: 0, new_w: 1, new_k: 1, d: 2, f: 1, live: true, rid: rv.rid, zone: rv.zone, w: 1, k: 1, rroot, rpath, root, fin: zk::Fin::Batch(real, path), rs: r1, cs: rid };
        let hidden = [(CLOSED, c.root, c.cs), (RESERVED, c.rroot, c.rs)];
        freshen(&roll_msg(&c, a.seq + 1), &hidden, &hidden.map(|h| zk::anchor(h.0, h.1))).unwrap()
    }).collect();
    assert!(m[0].get("new") == m[1].get("new") && m[0].get("r") == m[1].get("r") && m[0].get("sigma") != m[1].get("sigma"));
    for i in 0..4 { for s in [Set::new(RESERVED, &set), Set::new(CLOSED, &fin), Set::new(ROOTS, &[(CLOSED, &fin), (RESERVED, &set)].map(|(k, l)| zk::anchor(k, zk::tree(l, None).0)))] { s.upload(&net, &[i]); } }
    let r: Vec<_> = (0..4).map(|i| net.call(i, &m[(i >= 2) as usize]).unwrap()).collect();
    assert!(r.iter().all(|r| r.head == "200 ACK"), "{:?}", r.iter().map(|r| &r.head).collect::<Vec<_>>());
    let stmt = |m: &Msg| step_stmt(&a.acct(), a.seq + 1, m.get("new").unwrap(), m.get("r").unwrap(), m.get("sigma").unwrap());
    for m in &m { assert_eq!((0..4).filter(|&i| p.sig_ok(i, &stmt(m), r[i].get("sig").unwrap())).count(), 2); } // a certificate needs 3
}
/// Opening, renewal, exit and an empty step look the same to a relay; so do zone size and lock.
#[test]
fn opening_renewing_leaving_and_idling_look_alike() {
    // (n = 10, q = 3: K = 1 for s = 4, K = 3 for s = 7)
    let play = |old: Option<usize>, zone: u64, b: u64| {
        let mut a = client(100);
        let (net, p) = net(10, 1, 3, &[a.clone()]);
        let t = Tape { net: &net, log: Mutex::new(vec![]), flaky: false, seen: Default::default() };
        let set = [a.reserve(&t, &p, mask(&[0, 1, 2, 3])).unwrap()];
        let fin = a.close(&t, &p, 0, &set);
        let (_, leaf) = a.roll(&t, &p, old, zone, &set, &fin).unwrap();
        assert_eq!((a.b, a.pool.contains_key(&fr(leaf))), (b, true)); // padding enters the list too
        canon(t.log.into_inner().unwrap())
    };
    let small = mask(&[4, 5, 6, 7]);
    let renew = play(Some(0), small, 92);
    assert_eq!(renew, play(Some(0), 0, 100)); // exit
    assert_eq!(renew, play(None, small, 84)); // opening only
    assert_eq!(renew, play(None, 0, 92)); // an empty step
    assert_eq!(renew, play(Some(0), mask(&[0, 1, 2, 3, 4, 5, 6]), 76)); // another size
}
/// One account cannot fill the list quickly; a limited step is not lost and passes unchanged when the time is up.
#[test]
fn one_account_cannot_flood_the_list_and_is_never_locked_out() {
    use std::time::Duration;
    let (mut a, mut b) = (client(8), client(8));
    let (net, p) = net(4, 1, 3, &[a.clone(), b.clone()]);
    let rate = |r| for x in &net.0 { x.lock().unwrap().rate = r; };
    rate((2, Duration::from_secs(3600)));
    let mut set = vec![a.reserve(&net, &p, p.all()).unwrap()];
    set.push(a.reserve(&net, &p, 0).unwrap());
    let before = a.clone();
    assert!(heads(a.reserve(&net, &p, 0).err().unwrap()).contains("429 WAIT"));
    assert_eq!((a.seq, a.pending.is_some()), (2, true));
    // someone else: their own allowance is not affected; a bad proof in the victim's name uses up none either
    let mut m = b.clone();
    let good = roll_seen(&p, &mut m);
    for i in 0..4 { for _ in 0..5 { assert_eq!(net.call(i, &good.clone().with("proof", "00")).unwrap().head, "403 INVALID_PROOF"); } }
    set.push(b.reserve(&net, &p, p.all()).unwrap());
    set.push(b.reserve(&net, &p, 0).unwrap());
    // splitting the relays in two does not get past the limit either: a certificate needs 3 approvals
    let mut again = before;
    assert!(again.reserve(&net, &p, 0).is_err());
    rate((2, Duration::from_millis(1)));
    std::thread::sleep(Duration::from_millis(5));
    a.resume(&net, &p).unwrap();
    assert_eq!((a.seq, a.pending.is_none(), a.b), (3, true, 0));
    // the crowd measure: a has 3 leaves, b has 2
    set.push(a.certs[2].fr("r").unwrap());
    let mut c = client(0);
    for x in a.certs.iter().chain(&b.certs) { c.pool.insert(x.get("r").unwrap().into(), x.clone()); }
    assert_eq!([0, 1, 2].map(|k| c.crowd(&set, k)), [5, 2, 0]);
}
/// A valid step caught before being sent.
fn roll_seen(p: &Params, c: &mut Client) -> Msg {
    struct Dead;
    impl Net for Dead { fn call(&self, _: usize, _: &Msg) -> Option<Msg> { None } }
    assert!(c.reserve(&Dead, p, 0).is_err());
    let st = c.pending.as_ref().unwrap();
    let own: Vec<_> = st.hidden.iter().map(|h| zk::anchor(h.0, h.1)).collect();
    freshen(&st.m, &st.hidden, &own).unwrap()
}
/// A log longer than the limit must reopen too; once open the limit must be back.
#[test]
fn log_longer_than_the_rate_limit_replays() {
    let mut a = client(0);
    let (net, p) = net(1, 0, 1, &[a.clone()]);
    let path = std::env::temp_dir().join(format!("zkp-rate-{}", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let open = || Relay::open(0, SigningKey::from_bytes(&[1; 32]), p.clone(), &path).unwrap();
    let limit = { let mut r = net.0[0].lock().unwrap(); *r = open(); let l = r.rate.0; r.rate.0 = u32::MAX; l };
    for _ in 0..=limit { a.reserve(&net, &p, 0).unwrap(); }
    *net.0[0].lock().unwrap() = open();
    assert_eq!(net.0[0].lock().unwrap().rate.0, limit);
    a.reserve(&net, &p, 0).unwrap();
    std::fs::remove_file(&path).unwrap();
}
/// Someone without an account on the network receives a payment, the account opens with the first collection, then they spend.
#[test]
fn a_payment_opens_an_account_which_can_then_pay() {
    let mut a = client(16);
    let (net, p) = net(4, 1, 3, &[a.clone()]);
    let mut set = vec![a.reserve(&net, &p, p.all()).unwrap(), a.reserve(&net, &p, p.all()).unwrap()];
    let (mut b, mut eve) = (join(), join());
    assert!(heads(b.reserve(&net, &p, 0).err().unwrap()).contains("404 UNKNOWN_ACCOUNT")); // no account without receiving a payment
    b.pending = None;
    let mut slips = vec![];
    for i in 0..12 {
        let bill = b.invoice();
        slips.push(a.pay(&net, &p, i / 8, i % 8, &bill, 1, &set, &mut || ()).unwrap());
        if i == 2 { // cannot be opened below the fee
            for m in &slips { b.accept(&net, &p, m).unwrap(); }
            let few: Vec<_> = b.inbox.iter().map(|x| x.1).collect();
            assert!(heads(b.claim(&net, &p, &few).err().unwrap()).contains("TOO_FEW"));
        }
    }
    assert!(heads(eve.accept(&net, &p, &slips[0]).err().unwrap()).contains("NOT_MY_INVOICE")); // whoever steals the certificate cannot collect it
    assert!(heads(b.accept(&net, &p, &slips[0]).err().unwrap()).contains("ALREADY_ACCEPTED"));
    let weak = slips[3].get("cert").unwrap().split(',').take(2).collect::<Vec<_>>().join(",");
    assert!(heads(b.accept(&net, &p, &slips[3].clone().with("cert", weak)).err().unwrap()).contains("BAD_CERT"));
    for m in &slips[3..] { b.accept(&net, &p, m).unwrap(); }
    let paid: Vec<_> = b.inbox.iter().map(|x| x.1).collect();
    let used = b.inbox.clone();
    assert_eq!(b.claim(&net, &p, &paid).unwrap(), 8 - p.fee);
    assert_eq!((b.b, b.fresh, b.inbox.len()), (4, false, 4));
    assert_eq!(b.claim(&net, &p, &paid).unwrap(), 4); // the second collection is free
    // the same payment cannot be collected in a second step, nor twice in one step
    let mut thief = b.clone();
    thief.inbox = used[..1].to_vec();
    assert!(heads(thief.claim(&net, &p, &paid).err().unwrap()).contains("ALREADY_SETTLED"));
    let mut thief = b.clone();
    let bill = thief.invoice();
    let d = { a.resv[1].slots[4] = Slot::default(); a.pay(&net, &p, 1, 4, &bill, 1, &set, &mut || ()).unwrap() };
    thief.accept(&net, &p, &d).unwrap();
    thief.inbox.push(thief.inbox[0].clone());
    let one = [thief.inbox[0].1];
    assert!(heads(thief.claim(&net, &p, &one).err().unwrap()).contains("400 BAD sigma"));
    // the new account is now an ordinary member
    set.push(b.reserve(&net, &p, p.all()).unwrap());
    let d = b.spend(&net, &p, 0, 0, "event", &set, &mut || ()).unwrap();
    b.finalize(&net, &p, &d).unwrap();
    assert_eq!(b.b, 0);
}
/// The same slot is paid to K receivers: all get their money, the cheater pays for all of it, total money does not grow.
#[test]
fn double_spending_payer_pays_every_recipient() {
    let (mut a, mut b) = (client(96), client(0));
    a.unit = 3;
    let (net, p) = net(10, 1, 3, &[a.clone(), b.clone()]);
    net.0[9].lock().unwrap().evil = true;
    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    for g in 0..4 {
        a.resv[0].slots[0] = Slot::default();
        let bill = b.invoice();
        let d = a.pay_to(&net, &p, 0, 0, &bill, 2, &set, &[2 * g, 2 * g + 1, 9], &mut || ()).unwrap();
        b.accept(&net, &p, &d).unwrap();
    }
    let paid: Vec<_> = b.inbox.iter().chain(&a.inbox).map(|x| x.1).collect();
    assert_eq!(b.claim(&net, &p, &paid).unwrap(), 2 * p.k(p.n));
    assert_eq!(a.inbox.len(), 4); // each copy has its own change
    assert_eq!(a.claim(&net, &p, &paid).unwrap(), 4);
    let l = a.close(&net, &p, 0, &set);
    a.settle(&net, &p, 0, &set, &l).unwrap();
    assert_eq!((a.b, b.b), (88, 8)); // 96 units are conserved
}
#[test]
fn claim_circuit_rejects_cheating() {
    let (sk, z) = (Fr::from(7u64), Fr::from(9u64));
    let note = |i: u64| zk::Note { nf: Fr::from(i), rho: z, a: 3, t: z, path: None };
    let ls: Vec<_> = (0..4).map(|i| note(i).leaf(sk)).collect();
    let mut pay: Vec<_> = (0..8u64).map(|i| zk::Note { path: (i < 4).then(|| zk::tree(&ls, Some(i as usize)).1), ..note(i) }).collect();
    let c = zk::Claim { cs: Fr::from(23u64), sk, b: 0, r0: z, r1: z, open: true, fee: 12, root: zk::tree(&ls, None).0, pay: pay.clone() };
    let (ok, n) = sat(c.clone());
    assert!(ok);
    println!("number of constraints: claim {n}");
    assert!(!sat(zk::Claim { b: 1, ..c.clone() }).0); // an account cannot be opened with a balance
    assert!(sat(zk::Claim { b: 1, open: false, ..c.clone() }).0);
    assert!(!sat(zk::Claim { fee: 13, ..c.clone() }).0); // it cannot be opened without paying the fee
    assert!(!sat(zk::Claim { sk: Fr::from(8u64), ..c.clone() }).0); // someone else's payment
    pay[0].a = 5;
    assert!(!sat(zk::Claim { pay: pay.clone(), ..c.clone() }).0); // the amount cannot be inflated
    pay[0].a = 3;
    pay[4].path = pay[3].path.clone();
    assert!(!sat(zk::Claim { pay, ..c }).0); // a payment not in the list
}
/// The split proof: the two shares give exactly the slot value; a negative share or an inflated total is refused.
#[test]
fn split_circuit_rejects_cheating() {
    // The public values stay fixed and the witness changes: that is exactly what a cheating payer can do.
    struct Forge { sp: zk::Split, vc: Fr }
    impl Forge { fn passes(&self) -> bool {
        let pf = zk::prove(zk::k_split(), self.sp.clone());
        let mut u = self.sp.public();
        assert!(zk::verify(zk::k_split(), &u, &pf));
        u[2] = self.vc;
        zk::verify(zk::k_split(), &u, &pf)
    } }
    let z = Fr::from(9u64);
    let sp = |a| zk::Split { x: [Fr::from(1u64), Fr::from(2u64)], a, t: [z; 2], s: z };
    let (ok, n) = sat(sp([3, 4]));
    assert!(ok);
    println!("number of constraints: split {n}");
    assert!(sat(sp([7, 0])).0);
    assert!(!sat(sp([1 << 41, 0])).0); // negative numbers in the field are far above this bound
    assert!(Forge { sp: sp([3, 4]), vc: zk::value(7, z) }.passes());
    assert!(!Forge { sp: sp([7, 4]), vc: zk::value(7, z) }.passes()); // the total exceeds the slot value
    assert!(!Forge { sp: sp([3, 4]), vc: zk::value(7, Fr::from(8u64)) }.passes()); // another slot's value
}
/// Many units with one slot: the receiver verifies the amount, and what relays see does not depend on it.
#[test]
fn amounts_are_hidden_from_relays_and_proven_to_the_recipient() {
    let slips = Mutex::new(vec![]);
    let play = |unit: u64, amount: u64| {
        let mut a = client(8000);
        let (net, p) = net(4, 1, 3, &[a.clone()]);
        let t = Tape { net: &net, log: Mutex::new(vec![]), flaky: false, seen: Default::default() };
        a.unit = unit;
        let set = [a.reserve(&t, &p, p.all()).unwrap()];
        let mut b = join();
        let bill = b.invoice();
        assert!(heads(a.pay(&t, &p, 0, 0, &bill, unit + 1, &set, &mut || ()).err().unwrap()).contains("BAD payment"));
        let m = a.pay(&t, &p, 0, 0, &bill, amount, &set, &mut || ()).unwrap();
        let again = a.pay(&t, &p, 0, 0, &bill, amount, &set, &mut || ()).unwrap(); // a lost certificate can be obtained again unchanged
        assert_eq!((again.get("l1"), again.get("l2"), again.get("nf"), a.inbox.len()), (m.get("l1"), m.get("l2"), m.get("nf"), 1));
        assert!(heads(b.accept(&t, &p, &m.clone().with("amount", (amount + 1).to_string())).err().unwrap()).contains("WRONG_AMOUNT"));
        // if the shares are changed the approvals do not match; if the proof is changed both relay and receiver refuse it
        let other = hex(&zk::prove(zk::k_split(), zk::Split { x: [Fr::from(1u64); 2], a: [1, 1], t: [Fr::from(1u64); 2], s: Fr::from(1u64) }));
        for (lie, no) in [(m.clone().with("l2", m.get("l1").unwrap()), "BAD_CERT"), (m.clone().with("split", other), "BAD_SPLIT")] {
            assert!(net.call(0, &lie).unwrap().head.contains(no));
            assert!(heads(b.accept(&t, &p, &lie).err().unwrap()).contains(no));
        }
        slips.lock().unwrap().push(m.clone());
        assert_eq!(b.accept(&t, &p, &m).unwrap(), amount);
        let paid = [b.inbox[0].1, a.inbox[0].1];
        assert_eq!(b.claim(&t, &p, &paid).unwrap(), amount - p.fee);
        assert_eq!(a.claim(&t, &p, &paid).unwrap(), unit - amount); // the change
        let l = a.close(&t, &p, 0, &set);
        a.settle(&t, &p, 0, &set, &l).unwrap();
        assert_eq!((a.b, b.b), (8000 - amount, amount - p.fee));
        let log = t.log.into_inner().unwrap();
        assert!(log.iter().all(|m| m.get("w").is_err() && m.get("s").is_err() && m.get("invoice").is_err() && m.get("amount").is_err() && m.get("blind").is_err())); // only the receiver has the opening
        canon(log)
    };
    assert_eq!(play(5, 4), play(1000, 37));
    // If a receiver gets the same amount from slots of different sizes the certificates look alike: they carry neither slot value nor change.
    slips.lock().unwrap().clear();
    play(50, 37);
    play(1000, 37);
    let s = slips.into_inner().unwrap();
    assert!(s.iter().all(|m| m.get("w").is_err() && m.get("s").is_err() && m.get("amount") == Ok("37")));
    let shape = |m: &Msg| m.f.iter().map(|(k, v)| (k.clone(), v.len())).collect::<Vec<_>>();
    assert_eq!(shape(&s[0]), shape(&s[1]));
}
/// In two worlds u_b receives a payment, closes its old reservation and opens a new one; the other does nothing. When both follow the schedule
/// the pattern a relay sees is the same. An account that receives payments cannot be told from one that does not.
#[test]
fn scheduled_account_traffic_does_not_depend_on_activity() {
    let play = |b: usize| {
        let mut u = [client(8), client(8)];
        let mut payer = client(800);
        payer.unit = 100;
        let (net, p) = net(4, 1, 3, &[u[0].clone(), u[1].clone(), payer.clone()]);
        let t = Tape { net: &net, log: Mutex::new(vec![]), flaky: false, seen: Default::default() };
        let mut set: Vec<_> = u.iter_mut().map(|c| c.reserve(&t, &p, p.all()).unwrap()).collect();
        set.push(payer.reserve(&t, &p, p.all()).unwrap());
        let bill = u[b].invoice();
        let slip = payer.pay(&t, &p, 0, 0, &bill, 37, &set, &mut || ()).unwrap();
        u[b].accept(&t, &p, &slip).unwrap();
        let mut fin = vec![u[b].inbox[0].1];
        fin.extend(u[b].close(&t, &p, 0, &set));
        for i in 0..2 {
            let new = u[i].beat(&t, &p, p.all(), &set, &fin).unwrap();
            assert_eq!((new.is_some(), u[i].b, u[i].seq), if i == b { (true, 37, 3) } else { (false, 0, 3) });
        }
        let log = t.log.into_inner().unwrap();
        for c in &u { // after the opening exactly one CLAIM and one ROLL per account
            let kinds: Vec<_> = log.iter().filter(|m| m.head.starts_with("CERT") && m.get("acct") == Ok(&c.acct())).map(|m| m.get("kind").unwrap()).collect();
            assert_eq!(kinds, ["ROLL", "CLAIM", "ROLL"]);
        }
        canon(log)
    };
    assert_eq!(play(0), play(1));
}
/// When an interrupted beat is repeated the total is still one CLAIM and one ROLL.
#[test]
fn interrupted_beat_still_makes_one_claim_and_one_roll() {
    struct Cut<'a>(&'a Mem, &'static str);
    impl Net for Cut<'_> { fn call(&self, i: usize, m: &Msg) -> Option<Msg> { if m.head.starts_with(self.1) && i > 0 { None } else { self.0.call(i, m) } } }
    for cut in ["CLAIM", "ROLL"] {
        let mut a = client(0);
        let (net, p) = net(4, 1, 3, &[a.clone()]);
        assert!(a.beat(&Cut(&net, cut), &p, p.all(), &[], &[]).is_err());
        assert!(a.pending.is_some());
        assert_eq!(a.beat(&net, &p, p.all(), &[], &[]).unwrap(), None);
        assert_eq!((a.seq, a.b), (2, 0), "{cut}");
    }
}
/// In a K > 1 menu an idle user without any reservation sends the same kinds of proof as the others.
#[test]
fn idle_newcomer_uses_the_same_proof_kind_as_the_menu() {
    for (n, kind) in [(4, "BATCH"), (10, "SLOTS")] {
        let mut a = client(0);
        let (net, p) = net(n, 1, 3, &[a.clone()]);
        let t = Tape { net: &net, log: Mutex::new(vec![]), flaky: false, seen: Default::default() };
        a.beat(&t, &p, p.all(), &[], &[]).unwrap();
        let log = t.log.into_inner().unwrap();
        let modes: Vec<_> = log.iter().filter(|m| m.head.starts_with("ROLL")).map(|m| m.get("mode").unwrap()).collect();
        assert!(!modes.is_empty() && modes.iter().all(|m| *m == kind));
    }
}
/// Beats sent by a custodian look like the user's own idle beats; when the user is back they continue where it left off.
#[test]
fn courier_keeps_the_beat_while_the_user_is_offline() {
    let play = |away: bool| {
        let mut a = client(8);
        let (net, p) = net(4, 1, 3, &[a.clone()]);
        let t = Tape { net: &net, log: Mutex::new(vec![]), flaky: false, seen: Default::default() };
        if away {
            let stock = a.stock(&p, 2, p.all(), &[], &[]).unwrap();
            assert_eq!((a.seq, stock.len()), (0, 4));
            let mut certs = vec![];
            for x in &stock { let c = x.wire.send(&t, &p, &certs, &Default::default(), None).unwrap(); certs.push(c); }
            assert!(heads(a.clone().absorb(&p, &stock, &certs[1..]).err().unwrap()).contains("WRONG_PARCEL"));
            let forged = certs[0].clone().with("new", certs[1].get("new").unwrap());
            assert!(heads(a.clone().absorb(&p, &stock, &[forged]).err().unwrap()).contains("BAD_CERT"));
            assert_eq!(a.absorb(&p, &stock, &certs).unwrap(), 4);
        } else {
            a.unit = 100; // the balance is too low: an idle beat
            for _ in 0..2 { assert_eq!(a.beat(&t, &p, p.all(), &[], &[]).unwrap(), None); }
            a.unit = 1;
        }
        assert_eq!((a.seq, a.b), (4, 8));
        a.reserve(&net, &p, p.all()).unwrap(); // the account continues where it left off
        assert_eq!(a.b, 0);
        canon(t.log.into_inner().unwrap())
    };
    assert_eq!(play(true), play(false));
}
/// A beat prepared in advance with an old list cannot be told from one prepared with the current list, and relays see no list root.
#[test]
fn the_age_of_a_prepared_step_is_hidden() {
    let play = |stale: bool| {
        let (mut a, mut b) = (client(0), client(24));
        let (net, p) = net(4, 1, 3, &[a.clone(), b.clone()]);
        let mut worlds = vec![];
        for i in 0..2 { // in the second round both lists have grown
            let r = b.reserve(&net, &p, p.all()).unwrap();
            let set = a.shared_set(&net, &p, RESERVED, &[r]).unwrap();
            let l = b.close(&net, &p, i, &set.leaves);
            let fin = a.shared_set(&net, &p, CLOSED, &l).unwrap();
            worlds.push((set, fin));
        }
        assert!(worlds[0].0.leaves.len() < worlds[1].0.leaves.len() && worlds[0].1.leaves.len() < worlds[1].1.leaves.len());
        let (set, fin) = &worlds[!stale as usize];
        let stock = a.stock(&p, 1, p.all(), &set.leaves, &fin.leaves).unwrap();
        let all: Vec<&Set> = worlds.iter().flat_map(|w| [&w.0, &w.1]).collect();
        let mut courier = client(0);
        courier.refresh(&net, &p, &all).unwrap();
        let t = Tape { net: &net, log: Mutex::new(vec![]), flaky: false, seen: Default::default() };
        // a root not in the shared list is not silently revealed
        assert!(heads(stock[0].wire.send(&t, &p, &[], &courier.pool, Some(&[])).err().unwrap()).contains("ROOT_NOT_LISTED"));
        let mut certs = vec![];
        for x in &stock { certs.push(x.wire.send(&t, &p, &certs, &courier.pool, courier.anchors.as_deref()).unwrap()); }
        assert_eq!(a.absorb(&p, &stock, &certs).unwrap(), 2);
        let log = t.log.into_inner().unwrap();
        for s in all {
            let root = zk::tree(&s.leaves, None).0;
            for v in [fr(root), fr(zk::anchor(s.closed, root))] { assert!(!log.iter().any(|m| m.encode().contains(&v))); }
        }
        canon(log)
    };
    assert_eq!(play(true), play(false));
}
/// A hidden root can only be one the relays have checked; kind and commitment cannot be changed.
#[test]
fn hidden_roots_must_be_real_and_of_the_right_kind() {
    let sat = |c: zk::Fresh| { let cs = ConstraintSystem::<Fr>::new_ref(); c.generate_constraints(cs.clone()).unwrap(); cs.is_satisfied().unwrap() };
    let (root, s) = (Fr::from(5u64), Fr::from(6u64));
    let (acc, path) = zk::tree(&[Fr::from(1u64), zk::anchor(CLOSED, root)], Some(1));
    let c = zk::Fresh { kind: CLOSED, root, s, acc, path };
    assert!(sat(c.clone()));
    assert!(!sat(zk::Fresh { kind: RESERVED, ..c.clone() }));
    assert!(!sat(zk::Fresh { root: Fr::from(7u64), ..c.clone() }));
    assert!(!sat(zk::Fresh { acc: Fr::from(7u64), ..c }));

    let mut a = client(8);
    let (net, p) = net(4, 1, 3, &[a.clone()]);
    let good = roll_seen(&p, &mut a);
    let own: Vec<_> = a.pending.as_ref().unwrap().hidden.iter().map(|h| zk::anchor(h.0, h.1)).collect();
    // a made-up root cannot be slipped into the list of roots: neither directly nor with too few signatures
    for fake in [zk::anchor(CLOSED, root), root] { assert!(net.call(0, &Set::new(ROOTS, &[fake]).msgs()[0]).unwrap().head.starts_with("412 UNKNOWN_LEAF")); }
    let head = Msg::new("CERT zkp://net/set").with("kind", "HEAD").with("list", "CLOSED").with("pub", "0").with("gen", "0").with("count", "1").with("root", fr(root)).with("cert", "");
    assert_eq!(net.call(0, &head).unwrap().head, "403 BAD_CERT");
    for i in 0..4 { Set::new(ROOTS, &own).upload(&net, &[i]); }
    let send = |m: &Msg| net.call(0, m).unwrap().head;
    assert_eq!(send(&good.clone().with("fresh", good.get("rfresh").unwrap())), "403 STALE_ROOT");
    assert_eq!(send(&good.clone().with("rfresh", good.get("fresh").unwrap())), "403 STALE_ROOT");
    assert_eq!(send(&good.clone().with("com", fr(zk::hide(root, s)))), "403 INVALID_PROOF"); // another commitment
    assert_eq!(send(&good.clone().with("acc", fr(root))), "412 UNKNOWN_ROOT");
    assert_eq!(send(&good), "200 ACK");
}
/// A spend and a burn prepared with an old list cannot be told from ones prepared with the current list; `refresh` rebinds a prepared proof.
#[test]
fn the_age_of_a_prepared_spend_is_hidden() {
    let play = |stale: bool| {
        let (mut a, mut b) = (client(8), client(16));
        let (net, p) = net(4, 1, 3, &[a.clone(), b.clone()]);
        let r = a.reserve(&net, &p, p.all()).unwrap();
        let old = a.shared_set(&net, &p, RESERVED, &[r]).unwrap();
        if stale { a.prepare(0, 0, &old.leaves).unwrap(); }
        b.reserve(&net, &p, p.all()).unwrap();
        let last = b.reserve(&net, &p, p.all()).unwrap();
        let new = a.shared_set(&net, &p, RESERVED, &[r, last]).unwrap();
        assert!(old.leaves.len() < new.leaves.len());
        a.refresh(&net, &p, &[&old, &new]).unwrap();
        let acc = fr(zk::tree(a.anchors.as_ref().unwrap(), None).0);
        assert_eq!(a.resv[0].slots[0].ready.is_some(), stale);
        // a root not in the shared list: nothing is sent and the slot does not count as spent
        let t = Tape { net: &net, log: Mutex::new(vec![]), flaky: false, seen: Default::default() };
        let odd = [last, r];
        assert!(heads(a.spend(&t, &p, 0, 1, "event", &odd, &mut || ()).err().unwrap()).contains("ROOT_NOT_LISTED"));
        assert!(a.close(&t, &p, 0, &odd).is_empty() && t.log.lock().unwrap().is_empty() && a.resv[0].slots.iter().all(|s| !s.used));
        let mine = if stale { &old } else { &new };
        let d = a.spend(&t, &p, 0, 0, "event", &new.leaves, &mut || ()).unwrap();
        a.finalize(&t, &p, &d).unwrap();
        assert_eq!(a.close(&t, &p, 0, &mine.leaves).len(), 1);
        let log = t.log.into_inner().unwrap();
        let used: Vec<_> = log.iter().filter(|m| m.get("rfresh").is_ok()).collect();
        assert!(used.len() == 2 && used.iter().all(|m| m.get("acc") == Ok(&acc))); // SPEND and BURN, both with the current top root
        for s in [&old, &new] {
            let root = zk::tree(&s.leaves, None).0;
            for v in [fr(root), fr(zk::anchor(RESERVED, root))] { assert!(!log.iter().any(|m| m.encode().contains(&v))); }
        }
        canon(log)
    };
    assert_eq!(play(true), play(false));
}
/// Proofs are verified outside the lock at the same time; still a relay votes for a single event per slot and a single step per sequence number.
#[test]
fn concurrent_conflicting_requests_get_one_vote() {
    let mut a = client(100);
    let (net, p) = net(4, 1, 3, &[a.clone()]);
    // two places, as on a machine with four cores: on a larger one the test would not see a full relay
    net.0[0].lock().unwrap().gate = std::sync::Arc::new(Gate::new(2));
    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    a.prepare(0, 0, &set).unwrap();
    let mut b = a.clone(); // two different steps from the same state
    let race = |ms: &[Msg]| -> Vec<String> {
        let gate = std::sync::Barrier::new(ms.len());
        std::thread::scope(|s| {
            let hs: Vec<_> = ms.iter().map(|m| { let (gate, net) = (&gate, &net); s.spawn(move || { gate.wait(); net.call(0, m).unwrap().head }) }).collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        })
    };
    let one = |r: Vec<String>, no: &str| { assert_eq!(r.iter().filter(|h| *h == "200 ACK").count(), 1, "{r:?}"); assert!(r.iter().all(|h| h == "200 ACK" || h == no), "{r:?}"); };
    for s in a.resv[0].slots[0].ready.as_ref().unwrap().sets.clone() { s.upload(&net, &[0]); }
    // the proof is the same, the events differ; each request has its own stamp (a stamp lets one request through)
    let ev: Vec<_> = (0..8).map(|i| zkproto::gate::stamp(a.spend_msg(0, 0, &format!("event {i}"), &set).unwrap().0, zkproto::gate::WORK)).collect();
    one(race(&ev), "409 STATE_FORKED");
    // account steps: roll_seen gives a valid step that was not sent
    let steps = [roll_seen(&p, &mut a), roll_seen(&p, &mut b)].map(|m| zkproto::gate::stamp(m, WORK)); // without a stamp a full relay may answer 503
    let own: Vec<_> = a.pending.as_ref().unwrap().hidden.iter().map(|h| zk::anchor(h.0, h.1)).collect();
    Set::new(ROOTS, &own).upload(&net, &[0]);
    one(race(&steps), "409 STEP_CONFLICT");
    // the same request at the same time: all are approved, it is the same vote
    assert!(race(&vec![ev.iter().find(|m| net.call(0, m).unwrap().head == "200 ACK").unwrap().clone(); 4]).iter().all(|h| h == "200 ACK"));
    // a bad proof is refused outside the lock and leaves no state
    let (good, _, _, _) = a.spend_msg(0, 1, "x", &set).unwrap();
    assert_eq!(net.call(0, &good.clone().with("proof", ev[0].get("proof").unwrap())).unwrap().head, "403 INVALID_PROOF");
    assert_eq!(net.call(0, &good).unwrap().head, "200 ACK");
}
/// No answer relies on a vote that is not on disk; replaying the concurrently written log gives the same votes.
#[test]
fn concurrent_writes_are_durable_before_the_answer_and_replay() {
    let mut a = client(100);
    let (net, p) = net(4, 1, 3, &[a.clone()]);
    let path = std::env::temp_dir().join(format!("zkp-group-{}-{}", std::process::id(), a.acct()));
    let open = || Relay::open(0, SigningKey::from_bytes(&[1; 32]), p.clone(), &path).unwrap();
    *net.0[0].lock().unwrap() = open();
    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    a.prepare(0, 0, &set).unwrap();
    for s in a.resv[0].slots[0].ready.as_ref().unwrap().sets.clone() { s.upload(&net, &[0]); }
    let mut ms: Vec<_> = certs(&p, 60); // writes independent of each other
    ms.extend((0..4).map(|i| a.spend_msg(0, 0, &format!("event {i}"), &set).unwrap().0)); // four conflicting spends
    let ms: Vec<_> = ms.iter().cycle().take(2 * ms.len()).cloned().collect(); // all twice: a repeat must wait for the first write too
    // The four spends share one stamp, so a full relay turns three of them away with 503 and decides nothing. Ask again like a client:
    // otherwise a spend whose first copy was turned away could win with its second, and count once.
    let say = |m: &Msg| loop { let h = net.call(0, m).unwrap().head; if !h.starts_with("503 BUSY") { return h; } std::thread::sleep(std::time::Duration::from_millis(5)); };
    // the relay starts out full, as happens on a small machine
    let gate = std::sync::Arc::new(Gate::new(2));
    net.0[0].lock().unwrap().gate = gate.clone();
    let full = [gate.enter(WORK).unwrap(), gate.enter(WORK).unwrap()];
    let heads: Vec<String> = std::thread::scope(|s| {
        s.spawn(move || { std::thread::sleep(std::time::Duration::from_millis(50)); drop(full); });
        let hs: Vec<_> = (0..16).map(|k| { let (ms, say) = (&ms, &say); s.spawn(move || ms.iter().skip(k).step_by(16).map(|m| (m, say(m))).map(|(m, h)| {
            if h == "200 ACK" { assert_eq!(say(m), "200 ACK"); }
            h
        }).collect::<Vec<_>>()) }).collect();
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    assert_eq!(heads.iter().filter(|h| *h == "200 ACK").count(), 2, "{heads:?}"); // a single event, asked twice
    let (w, s, k) = net.0[0].lock().unwrap().durable().unwrap();
    assert!(w == s && k <= w, "written {w}, synced {s}, syncs {k}");
    let say = |m: &Msg| { let r = net.call(0, m).unwrap(); (r.head, r.f.get("sig").cloned()) };
    let before: Vec<_> = ms[60..64].iter().map(say).collect();
    *net.0[0].lock().unwrap() = open();
    for s in a.resv[0].slots[0].ready.as_ref().unwrap().sets.clone() { s.upload(&net, &[0]); }
    assert_eq!(before, ms[60..64].iter().map(say).collect::<Vec<_>>());
    std::fs::remove_file(&path).unwrap();
}
fn certs(p: &Params, n: u64) -> Vec<Msg> { let mut v = vec![]; certify(p, n, |m| v.push(m)); v }
/// Even if memory is filled with free uploads the approved roots stay: a spend using the shared list passes without uploading anything.
/// A restarted relay also remembers its votes and the leaves of approved roots.
#[test]
fn free_uploads_cannot_evict_agreed_roots_and_votes_survive_restart() {
    let mut a = client(16);
    let (net, p) = net(4, 1, 3, &[a.clone()]);
    let path = std::env::temp_dir().join(format!("zkp-flood-{}-{}", std::process::id(), a.acct()));
    let open = || Relay::open(0, SigningKey::from_bytes(&[1; 32]), p.clone(), &path).unwrap();
    *net.0[0].lock().unwrap() = open();
    for x in &net.0 { x.lock().unwrap().max_roots = 3; }
    let junk = certify(&p, 5, |c| for i in 0..4 { net.call(i, &c).unwrap(); });
    let r = a.reserve(&net, &p, p.all()).unwrap();
    let set = a.shared_set(&net, &p, RESERVED, &[r]).unwrap();
    a.refresh(&net, &p, &[&set]).unwrap();
    a.prepare(0, 0, &set.leaves).unwrap();
    a.prepare(0, 1, &set.leaves).unwrap();
    let size = || std::fs::metadata(&path).unwrap().len();
    let before = size();
    for i in 0..5 { for j in 0..5 { if i != j { Set::new(RESERVED, &[junk[i], junk[j]]).upload(&net, &[0, 1, 2, 3]); } } }
    assert_eq!(size(), before);
    let t = Tape { net: &net, log: Mutex::new(vec![]), flaky: false, seen: Default::default() };
    a.spend(&t, &p, 0, 0, "one", &set.leaves, &mut || ()).unwrap();
    assert!(t.log.lock().unwrap().iter().all(|m| m.head.starts_with("SPEND"))); // no SET was needed
    let again = a.spend_msg(0, 0, "one", &set.leaves).unwrap().0;
    let fork = a.spend_msg(0, 0, "two", &set.leaves).unwrap().0;
    let two = a.spend_msg(0, 1, "two", &set.leaves).unwrap();
    *net.0[0].lock().unwrap() = open();
    // the root cache was emptied but the list of roots can be uploaded again without checks
    for s in &two.3 { s.upload(&net, &[0]); }
    assert_eq!(net.call(0, &again).unwrap().head, "200 ACK");
    assert_eq!(net.call(0, &fork).unwrap().head, "409 STATE_FORKED");
    assert_eq!(net.call(0, &two.0).unwrap().head, "200 ACK");
    std::fs::remove_file(&path).unwrap();
}
/// Doubling slots: a single spend pays a large amount, money is conserved, and a relay sees no difference from a user with equal slots.
#[test]
fn doubling_slots_pay_large_amounts_in_one_spend() {
    let play = |n: usize, geo: bool| {
        let mut a = client(4000);
        let (net, p) = net(n, 1, 3, &[a.clone()]);
        let t = Tape { net: &net, log: Mutex::new(vec![]), flaky: false, seen: Default::default() };
        (a.geo, a.unit) = (geo, if geo { 1 } else { 128 });
        let set = [a.reserve(&t, &p, p.all()).unwrap()];
        let k = p.k(n);
        assert_eq!(a.b, 4000 - k * if geo { 255 } else { 8 * 128 }); // a quarter of the collateral for the same largest payment
        if geo { assert_eq!([1, 2, 3, 100, 128, 129].map(|x| a.slot_for(x)), [Some((0, 0)), Some((0, 1)), Some((0, 2)), Some((0, 7)), Some((0, 7)), None]); }
        let mut b = join();
        let (bill, i) = (b.invoice(), a.slot_for(100).unwrap().1);
        let m = a.pay(&t, &p, 0, i, &bill, 100, &set, &mut || ()).unwrap();
        assert_eq!(b.accept(&t, &p, &m).unwrap(), 100);
        assert_eq!(a.inbox[0].0.a, 28);
        let paid = [b.inbox[0].1, a.inbox[0].1];
        b.claim(&t, &p, &paid).unwrap();
        a.claim(&t, &p, &paid).unwrap();
        let l = a.close(&t, &p, 0, &set);
        a.settle(&t, &p, 0, &set, &l).unwrap();
        // with K > 1 the spent slot was not finalised: the refund of K-1 copies was not claimed
        assert_eq!((a.b, b.b), (4000 - 100 - 128 * (k - 1), 100 - p.fee));
        canon(t.log.into_inner().unwrap())
    };
    assert_eq!(play(4, true), play(4, false));
    play(10, true);
}
/// The shape bit is enforced in the circuit: the unit cannot leave its range, and no reservation opens with a unit of zero.
#[test]
fn slot_values_cannot_be_forged() {
    let (sk, z) = (Fr::from(7u64), Fr::from(9u64));
    let spend = |w: u64, i: usize| { let (root, path) = zk::tree(&[zk::resv(sk, z, 5, w)], Some(0)); sat(zk::Spend { sk, rid: z, i, tag: z, root, path, zone: 5, w, now: 0, rs: z }).0 };
    for i in 0..8 { assert!(spend(3, i) && spend(3 | zk::GEO, i)); }
    for w in [1 << 41, (1 << 41) | zk::GEO, zk::GEO - 1, 2 * zk::GEO] { assert!(!spend(w, 1), "{w}"); }
    let open = |w: u64, k: u64, b: u64| sat(zk::Roll { now: 0, rs: z, cs: z, sk, b, r0: z, r1: z, new_rid: z, new_zone: 0b111, new_w: w, new_k: k, d: 2, f: 1, live: false, rid: z, zone: 0, w: 1, k: 1,
        rroot: z, rpath: zk::Path::empty(), root: z, fin: zk::Fin::Batch([false; 8], zk::Path::empty()) }).0;
    assert!(open(1, 1, 8) && open(1 | zk::GEO, 1, 255));
    assert!(!open(1, 1, 7) && !open(1 | zk::GEO, 1, 254)); // too small a lock
    assert!(!open(0, 1, 255) && !open(zk::GEO, 1, 255)); // free slots
}
/// A full relay turns away a request without a stamp at once and queues a stamped one; more work goes first. The stamp is ready before the event.
#[test]
fn full_relay_serves_the_most_work_first() {
    let g = Gate::new(1);
    let hold = g.enter(0).unwrap(); // no stamp is asked for while idle
    assert_eq!(g.enter(WORK - 1).err().unwrap(), format!("503 BUSY {WORK}"));
    let order = Mutex::new(vec![]);
    std::thread::scope(|s| {
        for e in [WORK, WORK + 5, WORK + 2] {
            let (g, order) = (&g, &order);
            s.spawn(move || { let _p = g.enter(e).unwrap(); order.lock().unwrap().push(e); });
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
        drop(hold);
    });
    assert_eq!(order.into_inner().unwrap(), [WORK + 5, WORK + 2, WORK]);
    drop(g.enter(0).unwrap()); // the place was given back

    let mut a = client(100);
    let (net, p) = net(4, 1, 3, &[a.clone()]);
    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    a.prepare(0, 0, &set).unwrap();
    let (m, _, _, sets) = a.spend_msg(0, 0, "event", &set).unwrap();
    for s in &sets { s.upload(&net, &[0]); }
    assert!(effort(&m) >= WORK && effort(&a.spend_msg(0, 0, "another event", &set).unwrap().0) >= WORK); // the event does not invalidate the stamp
    assert!(effort(&m.clone().with("nf", fr(Fr::from(5u64)))) < WORK); // the stamp cannot be moved to another proof
    let gate = net.0[0].lock().unwrap().gate.clone();
    let bad = m.clone().with("proof", "00");
    assert_eq!(net.call(0, &bad).unwrap().head, "403 INVALID_PROOF");
    let mut all = vec![];
    while gate.free() > 0 { all.push(gate.enter(WORK).unwrap()); }
    assert_eq!(net.call(0, &bad).unwrap().head, "403 INVALID_PROOF"); // the same proof does not cause work twice
    let mut raw = m.clone();
    raw.f.remove("work");
    assert_eq!(net.call(0, &raw).unwrap().head, format!("503 BUSY {WORK}"));
    std::thread::scope(|s| {
        let h = s.spawn(|| net.call(0, &m).unwrap().head);
        std::thread::sleep(std::time::Duration::from_millis(100));
        assert!(!h.is_finished()); // in line
        all.pop();
        assert_eq!(h.join().unwrap(), "200 ACK");
    });
}
/// A client returns to a full relay with the work asked for; a malicious relay cannot demand unlimited work.
#[test]
fn client_adds_work_only_up_to_its_cap() {
    struct Busy(u32, Mutex<Vec<u32>>);
    impl Net for Busy { fn call(&self, _: usize, m: &Msg) -> Option<Msg> {
        let e = effort(m);
        self.1.lock().unwrap().push(e);
        Some(if e >= self.0 { Msg::new("200 OK") } else { Msg::new(&format!("503 BUSY {}", self.0)) })
    } }
    let b = Busy(WORK + 1, Mutex::new(vec![]));
    assert_eq!(ask(&b, 0, &Msg::new("CERT x")).unwrap().head, "200 OK");
    assert_eq!(b.1.lock().unwrap().len(), 2);
    let b = Busy(64, Mutex::new(vec![]));
    assert_eq!(ask(&b, 0, &Msg::new("CERT x")).unwrap().head, "503 BUSY 64");
    assert!(b.1.lock().unwrap()[1..].iter().all(|e| *e >= MAX_WORK) && b.1.lock().unwrap().len() == 4);
}
/// The birth epoch is hidden but its range is proven: an expired or not yet born reservation passes no circuit.
#[test]
fn birth_epoch_is_enforced_in_every_circuit() {
    let (sk, z, l) = (Fr::from(7u64), Fr::from(9u64), zk::LIFE);
    for (born, now, good) in [(0, 0, true), (0, l, true), (0, l + 1, false), (100, 100 + l, true), (100, 101 + l, false), (100, 99, false), (5, 3, false)] {
        let w = zk::born_at(3 | zk::GEO, born);
        let r = zk::resv(sk, z, 0b111, w);
        let (root, path) = zk::tree(&[r], Some(0));
        assert_eq!(sat(zk::Spend { sk, rid: z, i: 2, tag: z, root, path: path.clone(), zone: 0b111, w, now, rs: z }).0, good, "spend {born} {now}");
        assert_eq!(sat(zk::Burn { sk, rid: z, zone: 0b111, root, path: path.clone(), real: [true; 8], w, now, rs: z }).0, good, "burn {born} {now}");
        let (croot, cpath) = zk::tree(&[zk::batch(&(0..8).map(|i| zk::nullifier(sk, r, i)).collect::<Vec<_>>())], Some(0));
        let roll = zk::Roll { now, rs: z, cs: z, sk, b: 0, r0: z, r1: z, new_rid: z, new_zone: 0b111, new_w: zk::born_at(1, now), new_k: 1, d: 2, f: 1, live: true, rid: z, zone: 0b111, w, k: 1,
            rroot: root, rpath: path, root: croot, fin: zk::Fin::Batch([true; 8], cpath) };
        assert_eq!(sat(roll.clone()).0, good, "roll {born} {now}");
        // a new reservation cannot be shown as born in the future or before its lifetime; being born a little earlier only shortens its life
        if good {
            let new = |b: u64| sat(zk::Roll { new_w: zk::born_at(1, b), ..roll.clone() }).0;
            assert!(!new(now + 1));
            if now > 0 { assert!(new(now - 1)); }
            if now > l { assert!(new(now - l) && !new(now - l - 1)); }
        }
        // age is not checked in a fake closing, but there is no refund either
        let fake = zk::Roll { live: false, b: 8, ..roll.clone() };
        assert!(sat(fake.clone()).0 && !sat(zk::Roll { b: 7, ..fake }).0);
    }
}
/// Old records are deleted from memory and file; a deleted slot still cannot be spent a second time.
#[test]
fn old_records_are_deleted_and_their_slots_stay_dead() {
    let mut a = client(100);
    let (net, p) = net(4, 1, 3, &[a.clone()]);
    let path = std::env::temp_dir().join(format!("zkp-prune-{}", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let open = || Relay::open(0, SigningKey::from_bytes(&[1; 32]), p.clone(), &path).unwrap();
    *net.0[0].lock().unwrap() = open();
    let all = |to: u64| for r in &net.0 { r.lock().unwrap().advance(to); };
    let count = || net.0[0].lock().unwrap().records();
    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    let old = a.clone(); // a cheater keeps the state from before the slot was spent
    a.spend(&net, &p, 0, 0, "first", &set, &mut || ()).unwrap();
    let l = a.close(&net, &p, 0, &set);
    a.settle(&net, &p, 0, &set, &l).unwrap();
    assert_eq!(a.b, 99);
    assert_eq!(count(), (9, 2)); // a spend, 7 burns and 1 padding; the sigmas of two steps
    assert_eq!(net.call(0, &Msg::new("EPOCH zkp://net/local").with("to", "99")).unwrap().head, "405 UNKNOWN_COMMAND"); // cannot be advanced from outside

    all(zk::LIFE + GRACE);
    assert_eq!(count(), (9, 2)); // the oldest acceptable request still passes
    let mut cheat = old.clone();
    cheat.epoch = zk::LIFE;
    assert!(heads(cheat.spend(&net, &p, 0, 0, "second", &set, &mut || ()).err().unwrap()).contains("409 STATE_FORKED"));
    all(zk::LIFE + GRACE + 1);
    assert_eq!(count(), (0, 0));
    let mut cheat = old.clone();
    cheat.epoch = zk::LIFE; // the last valid proof, but the relay no longer accepts this epoch
    assert!(heads(cheat.spend(&net, &p, 0, 0, "second", &set, &mut || ()).err().unwrap()).contains("410 OLD_EPOCH"));
    let mut late = old.clone();
    assert_eq!(late.sync(&net, &p).unwrap(), zk::LIFE + GRACE + 1);
    assert!(late.resv[0].done); // the client knows it has expired too
    assert!(heads(late.prepare(0, 0, &set).err().unwrap()).contains("410 EXPIRED"));

    // the file shrinks, the epoch does not go back, the account continues where it left off
    let size = || std::fs::read_to_string(&path).unwrap();
    assert!(size().contains("SPEND ") && size().contains("BURN "));
    *net.0[0].lock().unwrap() = open();
    assert!(!size().contains("SPEND ") && !size().contains("BURN "));
    for _ in 0..2 {
        let e = net.0[0].lock().unwrap().epoch(); // the lock is released here; `count` takes it again
        assert_eq!((e, count()), (zk::LIFE + GRACE + 1, (0, 0)));
        *net.0[0].lock().unwrap() = open(); // a pruned file opens too
    }
    a.sync(&net, &p).unwrap();
    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    assert_eq!((a.due(0), a.due(zk::LIFE)), (vec![], vec![1]));
    a.spend(&net, &p, 1, 0, "new", &set, &mut || ()).unwrap();
    std::fs::remove_file(&path).unwrap();
}
/// Honest relays whose epochs have drifted, and a liar: the median stays in the honest range, and when the epoch changes the old proof is not sent.
#[test]
fn clients_agree_on_the_epoch_despite_a_liar() {
    let mut a = client(100);
    let (net, p) = net(4, 1, 3, &[a.clone()]);
    for (i, e) in [20_000, 10, 11, 10].into_iter().enumerate() { net.0[i].lock().unwrap().advance(e); }
    assert!((10..=11).contains(&a.sync(&net, &p).unwrap()));
    a.epoch = 10;
    let set = [a.reserve(&Flaky { net: &net, only: 0b1110 }, &p, p.all()).unwrap()];
    a.prepare(0, 0, &set).unwrap();
    a.epoch = 11;
    let m = a.spend_msg(0, 0, "event", &set).unwrap().0;
    assert_eq!(m.get("now"), Ok("11"));
    assert!(effort(&m) >= WORK);
}
/// A step voted on by a few relays is finished epochs later: the account does not lock up, old approvals stay valid.
#[test]
fn half_finished_steps_survive_epoch_changes() {
    let mut a = client(100);
    let (net, p) = net(4, 1, 3, &[a.clone()]);
    let all = |to: u64| for r in &net.0 { r.lock().unwrap().advance(to); };
    let cut = Flaky { net: &net, only: 0b0011 };
    let set = vec![a.reserve(&net, &p, p.all()).unwrap()];
    // 1. a real closing + a new opening, 2. a fake closing: both are left unfinished and complete long after GRACE
    let l = a.close(&net, &p, 0, &set);
    let mut e = 0;
    for old in [Some(0), None] {
        let b = a.b;
        assert!(a.roll(&cut, &p, old, p.all(), &set, &l).is_err());
        let m = a.pending.as_ref().unwrap().m.clone();
        e += GRACE + 20;
        all(e);
        assert!(net.call(2, &m).unwrap().head.starts_with("410 OLD_EPOCH")); // the old message no longer passes
        assert_eq!(a.sync(&net, &p).unwrap(), e);
        a.resume(&net, &p).unwrap();
        assert!(a.pending.is_none());
        assert_eq!(a.b, if old.is_some() { b } else { b - 8 });
        let r = a.resv.last().unwrap();
        assert_eq!(zk::born(r.w), e - GRACE - 20); // the life counts from the first attempt
        assert_eq!(m.get("r"), Ok(&fr(r.r)[..]));
    }
    // If the closed reservation has expired there is no new proof; the message at hand passes for GRACE more epochs
    let set: Vec<_> = a.resv.iter().map(|r| r.r).collect();
    let l = a.close(&net, &p, 1, &set);
    let end = zk::born(a.resv[1].w) + zk::LIFE;
    all(end);
    a.sync(&net, &p).unwrap();
    assert!(a.roll(&cut, &p, Some(1), 0, &set, &l).is_err());
    all(end + GRACE);
    a.epoch = end + GRACE;
    a.resume(&net, &p).unwrap();
    assert!(a.pending.is_none() && a.resv[1].done);
}
/// n fake but certified final slots to grow the closing list.
fn finals(p: &Params, from: u64, n: u64) -> Vec<Msg> {
    use ed25519_dalek::Signer;
    (from..from + n).map(|i| {
        let (nf, x) = (Fr::from(70_000 + i), Fr::from(1u64));
        let stmt = spend_stmt(&fr(nf), &fr(x), p.all());
        let c: Vec<_> = (0..p.fin(p.n)).map(|j| (j, hex(&SigningKey::from_bytes(&[j as u8 + 1; 32]).sign(stmt.as_bytes()).to_bytes()))).collect();
        Msg::new("CERT x").with("kind", "FINAL").with("nf", fr(nf)).with("x", fr(x)).with("zone", p.all().to_string()).with("cert", cert(&c))
    }).collect()
}
/// All of the relay's list state visible from outside, and record counts.
fn view(net: &Mem, i: usize) -> Vec<String> {
    let mut v = { let r = net.0[i].lock().unwrap(); vec![format!("{:?} {:?}", r.records(), r.stored())] };
    for k in ["RESERVED", "CLOSED", "ROOTS"] {
        for g in 0..12 { v.push(net.call(i, &Msg::new("PUBLISH x").with("kind", k).with("gen", g.to_string())).unwrap().encode()); }
        for form in ["LEAVES", "CERTS"] { for from in 0..60 { v.push(net.call(i, &Msg::new("FEED x").with("kind", k).with("form", form).with("from", from.to_string())).unwrap().encode()); } }
    }
    v
}
/// Old certificates are deleted; a payment certificate is collected years later too, but only once. A reopened relay is in the same state.
#[test]
fn old_certificates_are_deleted_but_payments_never_expire() {
    let (mut a, mut b) = (client(100), join());
    a.unit = 10;
    let (net, p) = net_cap(4, 1, 3, &[a.clone()], 8);
    let path = std::env::temp_dir().join(format!("zkp-trim-{}", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let open = || Relay::open(0, SigningKey::from_bytes(&[1; 32]), p.clone(), &path).unwrap();
    *net.0[0].lock().unwrap() = open();
    let grow = |from: u64| for c in finals(&p, from, 16) { for i in 0..4 { assert_eq!(net.call(i, &c).unwrap().head, "200 OK"); } };
    let restart = || for _ in 0..2 { let v = view(&net, 0); Relay::tidy(&net.0[0]).unwrap(); let kept = std::fs::read(&path).unwrap(); let r = open(); *net.0[0].lock().unwrap() = r; assert!(v == view(&net, 0), "reopening changed the state"); assert!(kept == std::fs::read(&path).unwrap(), "startup shortened more than compaction while running"); };
    let text = || std::fs::read_to_string(&path).unwrap();

    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    let bill = b.invoice();
    let slip = a.pay(&net, &p, 0, 0, &bill, 9, &set, &mut || ()).unwrap();
    b.accept(&net, &p, &slip).unwrap();
    let paid = b.inbox[0].1;
    grow(0);
    restart();
    assert!(b.shared_set(&net, &p, CLOSED, &[paid]).is_ok());
    let (full, size) = (net.0[0].lock().unwrap().stored().0, text().len());
    let mut e = 0;
    let mut later = |d: u64| { e += d; for r in &net.0 { r.lock().unwrap().advance(e); } };
    later(KEEP);
    assert_eq!(net.0[0].lock().unwrap().stored().0, full); // not deleted yet exactly at the limit
    later(1);
    assert!(net.0[0].lock().unwrap().stored().0 < full);
    for m in [Msg::new("PUBLISH x").with("kind", "CLOSED").with("gen", "0"), Msg::new("FEED x").with("kind", "CLOSED").with("form", "CERTS").with("from", "0")] { assert!(net.call(0, &m).unwrap().head.starts_with("410 GONE")); }
    restart();
    assert!(text().len() < size && text().contains("LEAVES "), "{} {size}", text().len());
    for h in ["OLD", "DONE", "LEAVES", "PASSED"] { assert_eq!(net.call(0, &Msg::new(&format!("{h} x")).with("sigma", fr(paid)).with("on", "")).unwrap().head, "405 UNKNOWN_COMMAND"); }

    // submitting an old burn/final certificate again does not grow the list; a payment certificate returns to it
    let n = net.0[0].lock().unwrap().stored();
    for c in finals(&p, 0, 2) { net.call(0, &c); }
    assert_eq!(net.0[0].lock().unwrap().stored(), n);
    b.sync(&net, &p).unwrap();
    assert!(heads(b.shared_set(&net, &p, CLOSED, &[paid]).err().unwrap()).contains("NOT_LISTED"));
    b.relist(&net, &p);
    let l = b.shared_set(&net, &p, CLOSED, &[paid]).unwrap().leaves;
    let note = b.inbox.clone();
    assert_eq!(b.claim(&net, &p, &l).unwrap(), 9 - p.fee);
    b.reserve(&net, &p, 0).unwrap(); // the collection step is no longer the last step: its vote is deleted
    assert!(net.0[0].lock().unwrap().stored().1 <= 2);
    restart();
    assert!(!text().contains("CLAIM zkp") && text().contains("DONE "));

    // the same certificate years later: it is listed again, but its mark is still there
    grow(100);
    later(5 * KEEP);
    restart();
    b.sync(&net, &p).unwrap();
    b.inbox = note;
    b.relist(&net, &p);
    let l = b.shared_set(&net, &p, CLOSED, &[paid]).unwrap().leaves;
    assert_eq!(heads(b.claim(&net, &p, &l).err().unwrap()).matches("409 ALREADY_SETTLED").count(), 4);
    b.pending = None;
    restart();
    // the network lives on
    b.inbox.clear();
    b.reserve(&net, &p, 0).unwrap();
    std::fs::remove_file(&path).unwrap();
}
/// Malicious publisher 0 serves genuine leaves in any order and with any (old) epoch number it likes.
struct Aged<'a> { net: &'a Mem, gen: usize, items: Vec<(Fr, Msg)> }
impl Net for Aged<'_> {
    fn call(&self, i: usize, m: &Msg) -> Option<Msg> {
        use ed25519_dalek::Signer;
        if i == 0 && m.head.starts_with("PUBLISH") {
            let root = fr(zk::tree(&self.items.iter().map(|x| x.0).collect::<Vec<_>>(), None).0);
            let sig = SigningKey::from_bytes(&[1; 32]).sign(head_stmt(0, RESERVED, self.gen, self.items.len(), &root).as_bytes());
            return Some(Msg::new("200 ACK").with("gen", self.gen.to_string()).with("count", self.items.len().to_string()).with("root", root).with("sig", hex(&sig.to_bytes())));
        }
        if i == 0 && m.head.starts_with("FEED") {
            let (from, certs) = (num::<usize>(m, "from").unwrap() - self.gen * 4, m.get("form").unwrap() == "CERTS");
            return Some(Msg::new("200 OK").with("items", self.items.iter().skip(from).map(|x| if certs { hex(x.1.encode().as_bytes()) } else { fr(x.0) }).collect::<Vec<_>>().join(",")));
        }
        self.net.call(i, m)
    }
}
/// Telling each user a different old epoch number gains no personal list: a client picks only a list of the epoch it looks at.
#[test]
fn publisher_cannot_personalise_lists_through_old_generations() {
    let (net, p) = net_cap(4, 1, 3, &[], 8);
    net.0[0].lock().unwrap().evil = true;
    let mut items = vec![];
    let all = certify(&p, 20, |c| { for i in 0..4 { net.call(i, &c); } items.push(c); });
    let last: Vec<_> = all[16..].iter().copied().zip(items[16..].iter().cloned()).collect(); // the honest ones' 4th epoch
    for gen in 0..4 {
        let mut own = last.clone();
        own.rotate_left(gen);
        own.swap(0, 1); // an order just for this user
        let bad = Aged { net: &net, gen, items: own.clone() };
        // the list is valid and approved by itself; the problem would be the client choosing it
        assert_eq!(client(0).set_from(&bad, &p, 0, RESERVED).unwrap().leaves, own.iter().map(|x| x.0).collect::<Vec<_>>());
        for _ in 0..10 { assert_eq!(client(0).shared_set(&bad, &p, RESERVED, &[all[17]]).unwrap().leaves, all[16..], "epoch {gen}"); }
    }
    // The current epoch but another length: since there is one vote per length, this was the remaining way to single out
    let bad = Aged { net: &net, gen: 4, items: vec![last[1].clone(), last[0].clone(), last[2].clone()] };
    assert_eq!(client(0).set_from(&bad, &p, 0, RESERVED).unwrap().leaves, [all[17], all[16], all[18]]);
    for _ in 0..20 { assert_eq!(client(0).shared_set(&bad, &p, RESERVED, &[all[17]]).unwrap().leaves, all[16..], "short list"); }
}
/// A malicious publisher cannot get unlimited roots approved with made-up epochs; the quota binds only itself.
#[test]
fn publisher_votes_are_limited_per_publisher() {
    use ed25519_dalek::Signer;
    let (net, p) = net(4, 1, 3, &[]);
    let l = certify(&p, 2, |c| for i in 0..4 { net.call(i, &c); });
    let root = fr(zk::tree(&l, None).0);
    let head = |j: usize, g: usize| {
        let sig = SigningKey::from_bytes(&[j as u8 + 1; 32]).sign(head_stmt(j, RESERVED, g, 2, &root).as_bytes());
        net.call(2, &Msg::new("HEAD x").with("pub", j.to_string()).with("kind", "RESERVED").with("gen", g.to_string()).with("count", "2").with("root", &root).with("pubsig", hex(&sig.to_bytes()))).unwrap().head
    };
    let ok = (0..HEAD_RATE.0 as usize + 50).filter(|g| head(0, *g) == "200 ACK").count();
    assert_eq!(ok, HEAD_RATE.0 as usize);
    assert!(head(0, 9999).starts_with("429 WAIT"));
    assert_eq!(head(0, 3), "200 ACK"); // a vote already given is repeated
    assert_eq!(head(1, 0), "200 ACK"); // other publishers are not affected
}

/// A payment to a zone-bound request passes from hand to hand without account or reservation; the total is conserved.
#[test]
fn a_received_payment_can_be_spent_without_claiming_it() {
    let mut a = client(64);
    a.unit = 8;
    let (net, p) = net(5, 1, 3, &[a.clone()]);
    let z = 0b01111;
    let set = [a.reserve(&net, &p, z).unwrap()];
    let (mut b, mut c, mut d) = (join(), join(), join());
    assert!(b.invoice_in(&p, 0b11).is_err() && b.invoice_in(&p, 1 << 5 | 7).is_err());
    let bill = b.invoice_in(&p, 0b11110).unwrap();
    let s = a.pay(&net, &p, 0, 0, &bill, 7, &set, &mut || ()).unwrap();
    assert_eq!(b.accept(&net, &p, &s).unwrap(), 7);
    let (l1, change) = (b.inbox[0].1, a.inbox[0].1);
    let mut all = vec![change, l1];
    // b pays 5 to c without an account, 2 is left as change
    b.prepare_pass(l1, &all).unwrap();
    let (bill, mut n) = (c.invoice_in(&p, z).unwrap(), 0);
    let s = b.pass(&net, &p, l1, &bill, 5, &all, &mut || n += 1).unwrap();
    assert_eq!((c.accept(&net, &p, &s).unwrap(), n, b.inbox.len(), b.inbox[0].0.a), (5, 1, 1, 2));
    // a repeat gives the same certificate and does not multiply the change; it cannot be turned into another payment
    let again = b.pass(&net, &p, l1, &bill, 5, &all, &mut || ()).unwrap();
    assert_eq!((again.get("l1"), b.inbox.len()), (s.get("l1"), 1));
    let other = d.invoice();
    assert!(heads(b.pass(&net, &p, l1, &other, 5, &all, &mut || ()).err().unwrap()).contains("SLOT_USED"));
    // c to d; b's change and a's change to d too: 5 + 2 + 1
    all.extend([c.inbox[0].1, b.inbox[0].1]);
    for (u, amount) in [(&mut c, 5), (&mut b, 2), (&mut a, 1)] {
        let (bill, l) = (d.invoice(), u.inbox[0].1);
        let s = u.pass(&net, &p, l, &bill, amount, &all, &mut || ()).unwrap();
        assert_eq!(d.accept(&net, &p, &s).unwrap(), amount);
        assert!(u.inbox.is_empty());
    }
    let l = d.inbox[0].1;
    assert!(heads(d.prepare_pass(l, &[l]).err().unwrap()).contains("NOT_ZONED")); // an old-style request can only be collected
    all.extend(d.inbox.iter().map(|x| x.1));
    assert_eq!(d.claim(&net, &p, &all).unwrap(), 8 - p.fee);
}

/// The same note cannot be spent twice, nor both spent and collected. The malicious relay approves everything.
#[test]
fn a_note_is_either_passed_once_or_claimed() {
    let mut a = client(16);
    let (net, p) = net(5, 1, 3, &[a.clone()]);
    net.0[1].lock().unwrap().evil = true;
    let z = 0b01111;
    let set = [a.reserve(&net, &p, z).unwrap()];
    let (mut b, mut c) = (join(), join());
    for i in 0..5 {
        let bill = b.invoice_in(&p, z).unwrap();
        let s = a.pay(&net, &p, 0, i, &bill, 1, &set, &mut || ()).unwrap();
        b.accept(&net, &p, &s).unwrap();
    }
    let all: Vec<_> = b.inbox.iter().map(|x| x.1).collect();
    let old = b.clone();
    let (x, y) = (c.invoice(), c.invoice());
    // two copies: 0,1,2 approve one; only 3 and the malicious 1 remain
    b.pass_to(&net, &p, all[0], &x, 1, &all, &[0, 1, 2], &mut || ()).unwrap();
    let e = old.clone().pass(&net, &p, all[0], &y, 1, &all, &mut || ()).err().unwrap();
    assert!(heads(e).contains("STATE_FORKED"));
    // a spent note cannot be collected: honest 0 and 2 refuse, and the other 3 approvals do not reach n-f = 4
    assert!(heads(old.clone().claim(&net, &p, &all).err().unwrap()).contains("ALREADY_SETTLED"));
    // the reverse: a collected note cannot be spent
    assert_eq!(b.claim(&net, &p, &all).unwrap(), 4 - p.fee);
    let e = old.clone().pass(&net, &p, all[1], &y, 1, &all, &mut || ()).err().unwrap();
    assert!(heads(e).contains("ALREADY_SETTLED"));
}

/// A note is spent only in its own zone and the zone must have K = 1; otherwise two disjoint quorums would approve two copies.
#[test]
fn a_note_is_bound_to_one_small_zone() {
    let sk = Fr::from(7u64);
    let mk = |real: u64, shown: u64| {
        let note = zk::Note { nf: Fr::from(1u64), rho: zk::zoned(Fr::from(2u64), real), a: 5, t: Fr::from(3u64), path: None };
        let l = note.leaf(sk);
        let (root, path) = zk::tree(&[l], Some(0));
        zk::Pass { sk, note, base: Fr::from(2u64), zone: shown, tag: Fr::from(4u64), root, path, cs: Fr::from(5u64) }
    };
    let ok = |c: zk::Pass| { let cs = ConstraintSystem::<Fr>::new_ref(); c.generate_constraints(cs.clone()).unwrap(); println!("PASS {} constraints", cs.num_constraints()); cs.is_satisfied().unwrap() };
    assert!(ok(mk(15, 15)));
    assert!(!ok(mk(15, 30)));
    // enlarging the amount changes the leaf
    let mut c = mk(15, 15); c.note.a = 6;
    assert!(!ok(c));
    // a wide zone: the relay refuses it even if the circuit passes
    let mut a = client(100);
    let (net, p) = net(10, 1, 3, &[a.clone()]);
    let set = [a.reserve(&net, &p, 0b1111).unwrap()];
    let mut b = join();
    assert!(b.invoice_in(&p, p.all()).is_err());
    let (base, rho) = (Fr::from(9u64), zk::zoned(Fr::from(9u64), p.all()));
    let bill = fr(zk::invoice(b.sk, rho));
    b.invoices.insert(bill.clone(), rho);
    b.zoned.insert(fr(rho), (base, p.all()));
    let s = a.pay(&net, &p, 0, 0, &bill, 1, &set, &mut || ()).unwrap();
    b.accept(&net, &p, &s).unwrap();
    let (l, x) = (b.inbox[0].1, a.invoice());
    assert!(heads(b.pass(&net, &p, l, &x, 1, &[l], &mut || ()).err().unwrap()).contains("ZONE_TOO_LARGE"));
}

/// The suggested wait is specific to note and person, does not change on repeats, and spreads evenly over the whole range.
#[test]
fn the_suggested_pause_is_fixed_and_uniform() {
    let (a, b, day) = (client(1), client(1), std::time::Duration::from_secs(86_400));
    let v: Vec<_> = (0..2000u64).map(|i| a.pause(Fr::from(i), day)).collect();
    assert!((0..2000u64).all(|i| a.clone().pause(Fr::from(i), day) == v[i as usize] && v[i as usize] <= day));
    assert!((0..100u64).filter(|i| b.pause(Fr::from(*i), day) == v[*i as usize]).count() < 3);
    for q in 0..8 { let n = v.iter().filter(|x| x.as_secs() / 10_800 == q).count(); assert!((160..340).contains(&n), "{q}: {n}"); }
    assert!(a.pause(Fr::from(1u64), day / 2).abs_diff(v[1] / 2) <= std::time::Duration::from_nanos(1)); // rounding
}

/// A received payment waits by default: spending early is refused without sending anything. Time counts from the first sight in the list and does not grow with attempts;
/// a payment already on its way does not wait; hurrying is only for the chosen note.
#[test]
fn a_received_note_waits_unless_the_user_hurries() {
    use std::time::{Duration, Instant};
    let day = Duration::from_secs(86_400);
    assert!(Client::new(1).linger == day && Client::join().linger == day);
    let mut a = client(24);
    let (net, p) = net(4, 1, 3, &[a.clone()]);
    let t = Tape { net: &net, log: Mutex::new(vec![]), flaky: false, seen: Default::default() };
    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    let mut b = Client::join();
    for i in 0..3 { let bill = b.invoice_in(&p, p.all()).unwrap(); let s = a.pay(&net, &p, 0, i, &bill, 1, &set, &mut || ()).unwrap(); b.accept(&net, &p, &s).unwrap(); }
    let mut l: Vec<Fr> = b.inbox.iter().map(|x| x.1).collect();
    l.sort_by_key(|x| b.pause(*x, day)); // the last note waits longest
    let bill = a.invoice();
    let secs = |e: Fail| { let h = heads(e); assert!(h.contains("425 PAUSE "), "{h}"); h.split("PAUSE ").nth(1).unwrap().chars().take_while(|c| c.is_ascii_digit()).collect::<String>().parse::<u64>().unwrap() };
    assert_eq!(b.waits(l[2]), b.pause(l[2], day)); // the time does not start before it is seen in the list
    std::thread::sleep(Duration::from_millis(1200));
    assert_eq!(b.waits(l[2]), b.pause(l[2], day));
    let first = Instant::now();
    b.shared_set(&net, &p, CLOSED, &l).unwrap(); // getting the list starts the time
    let listed = Instant::now(); // the time started at some moment between `first` and `listed`
    std::thread::sleep(Duration::from_millis(1200));
    let left = secs(b.pass(&t, &p, l[2], &bill, 1, &l, &mut || ()).err().unwrap());
    let full = b.pause(l[2], day).as_secs_f64();
    assert!((left as f64) < full && left as f64 > full - first.elapsed().as_secs_f64() - 1.0, "{left} {full}");
    assert!(t.log.lock().unwrap().is_empty()); // a relay does not see the attempt
    assert_eq!(b.inbox.len(), 3);
    // it passes when the time is up, not before
    b.linger = first.elapsed().mul_f64(day.as_secs_f64() / full) + Duration::from_secs(4);
    let need = b.pause(l[2], b.linger);
    secs(b.pass(&t, &p, l[2], &bill, 1, &l, &mut || ()).err().unwrap());
    // at every look: no permission before the time is up, no refusal after. True on a slow machine too.
    loop {
        let before = listed.elapsed();
        let left = b.waits(l[2]);
        if left.is_zero() { assert!(first.elapsed() + Duration::from_millis(50) >= need); break; }
        assert!(before < need + Duration::from_millis(50), "{before:?} {need:?}");
        std::thread::sleep(Duration::from_millis(50));
    }
    b.pass(&t, &p, l[2], &bill, 1, &l, &mut || ()).unwrap();
    // hurrying affects a single note; an unfinished payment is repeated without waiting
    b.linger = day * 365;
    b.hurry(l[1]);
    let x = a.invoice();
    assert!(b.pass_to(&net, &p, l[1], &x, 1, &l, &[0], &mut || ()).is_err());
    secs(b.pass(&net, &p, l[0], &x, 1, &l, &mut || ()).err().unwrap());
    b.pass(&net, &p, l[1], &x, 1, &l, &mut || ()).unwrap();
}
/// The spent mark survives a restart, a compacted log and later epochs.
#[test]
fn a_passed_note_stays_spent_after_restarts_and_epochs() {
    let mut a = client(8);
    let (mem, p) = net(4, 1, 3, &[a.clone()]);
    let path = std::env::temp_dir().join(format!("zkp-pass-{}", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let open = || Relay::open(0, SigningKey::from_bytes(&[1; 32]), p.clone(), &path).unwrap();
    *mem.0[0].lock().unwrap() = open();
    let set = [a.reserve(&mem, &p, p.all()).unwrap()];
    let (mut b, mut c) = (join(), join());
    let bill = b.invoice_in(&p, p.all()).unwrap();
    let s = a.pay(&mem, &p, 0, 0, &bill, 1, &set, &mut || ()).unwrap();
    b.accept(&mem, &p, &s).unwrap();
    let (l, thief) = (b.inbox[0].1, b.clone());
    let (x, y) = (c.invoice(), c.invoice());
    b.pass(&mem, &p, l, &x, 1, &[l], &mut || ()).unwrap();
    for t in 1..3 {
        *mem.0[0].lock().unwrap() = open(); // the second opening reads the compacted line
        for r in &mem.0 { r.lock().unwrap().advance(200 * t); }
        let e = thief.clone().pass(&mem, &p, l, &y, 1, &[l], &mut || ()).err().unwrap();
        assert_eq!(heads(e).matches("STATE_FORKED").count(), 4);
    }
    let txt = std::fs::read_to_string(&path).unwrap();
    assert!(txt.contains("PASSED ") && !txt.contains("PASS zkp"));
    std::fs::remove_file(&path).unwrap();
}

/// A new root waits for at most 3 more roots even if the list of roots is long. The other lists stay sparse.
#[test]
fn a_new_root_is_listed_soon_even_in_an_old_network() {
    let sk: Vec<_> = (0..4).map(|i| SigningKey::from_bytes(&[i as u8 + 1; 32])).collect();
    let (net, p) = net(4, 1, 3, &[]);
    let head = |k: Kind, n: usize| {
        let root = fr(Fr::from(1_000_000 + n as u64));
        let (st, l) = (head_stmt(0, k, 0, n, &root), if k == CLOSED { "CLOSED" } else { "RESERVED" });
        let c = (0..3).map(|i| format!("{i}={}", hex(&ed25519_dalek::Signer::sign(&sk[i], st.as_bytes()).to_bytes()))).collect::<Vec<_>>().join(",");
        Msg::new("CERT x").with("kind", "HEAD").with("pub", "0").with("list", l).with("gen", "0").with("count", n.to_string()).with("root", root).with("cert", c)
    };
    let all: Vec<Fr> = (1..=203).map(|n| zk::anchor(CLOSED, Fr::from(1_000_000 + n as u64))).collect();
    for n in 1..=203 { let m = head(CLOSED, n); for i in 0..4 { assert_eq!(net.call(i, &m).unwrap().head, "200 OK"); } }
    // on the old grid the stop before 200 was 192 and the next 208
    let s = client(0).shared_set(&net, &p, ROOTS, &[all[199]]).unwrap();
    assert_eq!(s.leaves, all[..200]);
    assert!(client(0).shared_set(&net, &p, ROOTS, &[all[200]]).is_err());
    assert!(!listed_at(CLOSED, 200) && !listed_at(RESERVED, 200) && listed_at(ROOTS, 200) && !listed_at(ROOTS, 201));
    // an off-grid length of another list is still not approved
    let r = fr(Fr::from(5u64));
    let m = Msg::new("HEAD x").with("pub", "0").with("kind", "CLOSED").with("gen", "0").with("count", "200").with("root", &r)
        .with("pubsig", hex(&ed25519_dalek::Signer::sign(&sk[0], head_stmt(0, CLOSED, 0, 200, &r).as_bytes()).to_bytes()));
    assert_eq!(net.call(1, &m).unwrap().head, "403 BAD_HEAD");
}

/// n signed reservation certificates of made-up accounts: fills the list cheaply.
fn filler_cert(i: u64) -> (Fr, Msg) {
    let (a, r) = (fr(Fr::from(i)), Fr::from(5_000_000 + i));
    let st = step_stmt(&a, 1, &a, &fr(r), &a);
    let c = (0..4u8).map(|j| format!("{j}={}", hex(&ed25519_dalek::Signer::sign(&SigningKey::from_bytes(&[j + 1; 32]), st.as_bytes()).to_bytes()))).collect::<Vec<_>>().join(",");
    (r, Msg::new("CERT x").with("kind", "ROLL").with("acct", &a).with("seq", "1").with("new", &a).with("r", fr(r)).with("sigma", &a).with("cert", c))
}
/// Publisher 0 gives a made-up number when asked for the beat.
struct FutureTick<'a>(&'a Mem);
impl Net for FutureTick<'_> {
    fn call(&self, i: usize, m: &Msg) -> Option<Msg> {
        let a = self.0.call(i, m)?;
        let lie = i == 0 && m.head.starts_with("PUBLISH") && m.get("gen") == Ok(&TICK.to_string()[..]) && a.head == "200 ACK";
        Some(if lie { a.with("gen", (TICK + 999).to_string()) } else { a })
    }
}

/// A quiet network: a leaf stuck on the grid is listed with a beat and can be spent while roots are hidden.
#[test]
fn a_tick_lists_a_waiting_leaf_in_a_quiet_network() {
    let mut a = client(16);
    let (net, p) = net(5, 1, 3, &[a.clone()]);
    for i in 1..=32 { let (_, m) = filler_cert(i); for x in 0..5 { assert_eq!(net.call(x, &m).unwrap().head, "200 OK"); } }
    let r = a.reserve(&net, &p, 0b01111).unwrap(); // the 33rd leaf; the next length on the grid is 36
    assert!(heads(a.shared_set(&net, &p, RESERVED, &[r]).err().unwrap()).contains("NOT_LISTED"));
    let tick = |t: u64| for x in &net.0 { x.lock().unwrap().tick(t); };
    tick(7);
    let s = a.shared_set(&net, &p, RESERVED, &[r]).unwrap();
    assert_eq!((s.leaves.len(), s.leaves[32]), (33, r));
    // a made-up beat number cannot shift the common beat
    assert_eq!(client(0).shared_set(&FutureTick(&net), &p, RESERVED, &[r]).unwrap().leaves.len(), 33);
    // anyone looking for a leaf on the grid still gets the list on the grid
    assert_eq!(client(0).shared_set(&net, &p, RESERVED, &[s.leaves[3]]).unwrap().leaves.len(), 32);
    // the root obtained is in the list of roots by the next beat at the latest
    tick(8);
    a.refresh(&net, &p, &[&s]).unwrap();
    a.spend(&net, &p, 0, 0, "quiet", &s.leaves, &mut || ()).unwrap();
    // a new beat contains new leaves too; the window stays the same
    let (l, m) = filler_cert(40);
    for x in 0..5 { net.call(x, &m).unwrap(); }
    tick(9);
    assert_eq!(a.shared_set(&net, &p, RESERVED, &[l, r]).unwrap().leaves.len(), 34);
}

/// The length is free at a beat; still a publisher cannot get a second list approved for the same beat, nor sign one after a restart.
#[test]
fn one_list_per_publisher_and_tick() {
    use ed25519_dalek::Signer;
    let (mut mem, p) = net(4, 1, 3, &[]);
    let path = std::env::temp_dir().join(format!("zkp-tick-{}", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let open = || Relay::open(1, SigningKey::from_bytes(&[2; 32]), p.clone(), &path).unwrap();
    mem.0[1] = Mutex::new(open());
    let ls: Vec<Fr> = (1..=19).map(|i| { let (l, m) = filler_cert(i); for x in 0..4 { mem.call(x, &m).unwrap(); } l }).collect();
    let head = |mem: &Mem, to: usize, t: usize, l: &[Fr]| {
        for m in Set::new(RESERVED, l).msgs() { mem.call(to, &m).unwrap(); }
        let root = fr(zk::tree(l, None).0);
        let sig = SigningKey::from_bytes(&[1; 32]).sign(head_stmt(0, RESERVED, TICK + t, l.len(), &root).as_bytes());
        mem.call(to, &Msg::new("HEAD x").with("pub", "0").with("kind", "RESERVED").with("gen", (TICK + t).to_string()).with("count", l.len().to_string()).with("root", &root).with("pubsig", hex(&sig.to_bytes()))).unwrap().head
    };
    assert_eq!(head(&mem, 1, 5, &ls[..17]), "200 ACK");
    assert_eq!(head(&mem, 1, 5, &ls[..17]), "200 ACK");
    assert_eq!(head(&mem, 1, 5, &ls[..19]), "409 HEAD_CONFLICT"); // another length
    assert_eq!(head(&mem, 1, 5, &ls[1..18]), "409 HEAD_CONFLICT"); // other content
    assert_eq!(head(&mem, 1, 6, &ls[..19]), "200 ACK");
    let ask = |mem: &Mem, t: usize| mem.call(1, &Msg::new("PUBLISH x").with("kind", "RESERVED").with("gen", (TICK + t).to_string())).unwrap();
    assert_eq!(ask(&mem, 0).head, "404 NO_TICK");
    mem.0[1].lock().unwrap().tick(5);
    let first = ask(&mem, 5);
    assert_eq!(first.get("count"), Ok("19"));
    let (_, m) = filler_cert(30); mem.call(1, &m).unwrap();
    for _ in 0..2 {
        mem.0[1] = Mutex::new(open());
        mem.0[1].lock().unwrap().tick(5); // even if the clock goes back
        mem.0[1].lock().unwrap().tick(4);
        assert_eq!(ask(&mem, 5).get("root"), first.get("root"));
        assert_eq!(ask(&mem, 4).head, "404 NO_TICK");
        assert_eq!(head(&mem, 1, 5, &ls[..19]), "409 HEAD_CONFLICT");
    }
    std::fs::remove_file(&path).unwrap();
}

/// A note in an unfinished CLAIM cannot be spent: the same omega would link two messages, that is, the account and the spend; and the step could never get n-f approvals
/// again, locking the account.
#[test]
fn a_note_inside_a_pending_claim_cannot_be_passed() {
    struct Cut<'a>(&'a Mem, Mutex<Vec<Msg>>);
    impl Net for Cut<'_> { fn call(&self, i: usize, m: &Msg) -> Option<Msg> { self.1.lock().unwrap().push(m.clone()); if i > 1 && m.head.starts_with("CLAIM") { None } else { self.0.call(i, m) } } }
    let (mut a, mut b) = (client(8), client(1));
    let (net, p) = net(4, 1, 3, &[a.clone(), b.clone()]);
    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    for i in 0..2 {
        let bill = b.invoice_in(&p, p.all()).unwrap();
        let s = a.pay(&net, &p, 0, i, &bill, 1, &set, &mut || ()).unwrap();
        b.accept(&net, &p, &s).unwrap();
    }
    let all: Vec<_> = b.inbox.iter().map(|x| x.1).collect();
    let t = Cut(&net, Mutex::new(vec![]));
    b.prepare_pass(all[1], &all).unwrap(); // preparing is no protection
    assert!(b.claim(&t, &p, &all).is_err() && b.pending.is_some());
    for l in &all { assert!(heads(b.pass(&t, &p, *l, &a.invoice(), 1, &all, &mut || ()).err().unwrap()).contains("IN_PENDING_STEP")); }
    let log = t.1.into_inner().unwrap();
    assert!(log.iter().all(|m| !m.head.starts_with("PASS")));
    b.resume(&net, &p).unwrap(); // the account did not lock up
    assert_eq!((b.b, b.inbox.len()), (3, 0));
}

/// The game of Theorem 2 with PASS as the message in question: u_b spends the note, then both go to collect.
#[test]
fn transcripts_do_not_depend_on_who_passed() {
    let play = |b: usize| {
        let mut u = [client(100), client(100)];
        let mut a = client(100);
        let (net, p) = net(5, 1, 3, &[u[0].clone(), u[1].clone(), a.clone()]);
        let z = 0b01111;
        let set = [a.reserve(&net, &p, z).unwrap()];
        for i in 0..4 { // the payer is the attacker's too; the two users receive different amounts
            let bill = u[i % 2].invoice_in(&p, z).unwrap();
            let s = a.pay(&net, &p, 0, i, &bill, 1, &set, &mut || ()).unwrap();
            u[i % 2].accept(&net, &p, &s).unwrap();
        }
        let mut all: Vec<_> = (0..4).map(|i| u[i % 2].inbox[i / 2].1).collect();
        let t = Tape { net: &net, log: Mutex::new(vec![]), flaky: false, seen: Default::default() };
        for who in [0, 1, b] {
            let (l, bill) = (u[who].inbox[0].1, a.invoice());
            let s = u[who].pass(&t, &p, l, &bill, 1, &all, &mut || ()).unwrap();
            a.accept(&t, &p, &s).unwrap();
        }
        all.extend(a.inbox.iter().map(|x| x.1));
        // the idle one goes to collect in the same way too (`beat`)
        for c in &mut u { c.reserve(&t, &p, z).unwrap(); c.beat(&t, &p, z, &[], &all).unwrap(); }
        assert_eq!(u[b].b + 1, u[1 - b].b);
        canon(t.log.into_inner().unwrap())
    };
    let (x, y) = (play(0), play(1));
    assert!(x.len() > 15);
    assert_eq!(x, y);
}

/// A prepared PASS does not show the old list of roots after `refresh`.
#[test]
fn the_age_of_a_prepared_pass_is_hidden() {
    let play = |stale: bool| {
        let (mut a, mut b) = (client(8), join());
        let (net, p) = net(4, 1, 3, &[a.clone()]);
        let set = [a.reserve(&net, &p, p.all()).unwrap()];
        let mut ls = vec![];
        for i in 0..2 {
            let bill = b.invoice_in(&p, p.all()).unwrap();
            let s = a.pay(&net, &p, 0, i, &bill, 1, &set, &mut || ()).unwrap();
            b.accept(&net, &p, &s).unwrap();
            ls.push(b.shared_set(&net, &p, CLOSED, &[b.inbox[i].1]).unwrap());
            let last = ls.last().unwrap().clone();
            b.refresh(&net, &p, &[&last]).unwrap();
            if stale && i == 0 { b.prepare_pass(b.inbox[0].1, &last.leaves).unwrap(); }
        }
        let acc = fr(zk::tree(b.anchors.as_ref().unwrap(), None).0);
        let t = Tape { net: &net, log: Mutex::new(vec![]), flaky: false, seen: Default::default() };
        let l = b.inbox[0].1;
        b.pass(&t, &p, l, &a.invoice(), 1, &ls[1].leaves, &mut || ()).unwrap();
        let log = t.log.into_inner().unwrap();
        assert!(log.iter().filter(|m| m.get("fresh").is_ok()).all(|m| m.get("acc") == Ok(&acc)), "the old top root is visible");
        canon(log)
    };
    assert_eq!(play(true), play(false));
}

/// The log is compacted while the relay votes: nothing approved is lost and the reopened relay is in the same state.
#[test]
fn the_log_shrinks_while_the_relay_keeps_answering() {
    let mut a = client(100);
    let (net, p) = net_cap(4, 1, 3, &[a.clone()], 8);
    let path = std::env::temp_dir().join(format!("zkp-tidy-{}", std::process::id()));
    let tmp = path.with_extension("tmp");
    let _ = (std::fs::remove_file(&path), std::fs::remove_file(&tmp));
    let open = || Relay::open(0, SigningKey::from_bytes(&[1; 32]), p.clone(), &path).unwrap();
    *net.0[0].lock().unwrap() = open();
    for c in finals(&p, 0, 60) { assert_eq!(net.call(0, &c).unwrap().head, "200 OK"); }
    for r in &net.0 { r.lock().unwrap().advance(KEEP + 1); }
    a.sync(&net, &p).unwrap();
    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    a.prepare(0, 0, &set).unwrap();
    let sets = a.resv[0].slots[0].ready.as_ref().unwrap().sets.clone();
    for s in &sets { s.upload(&net, &[0]); }
    let votes: Vec<_> = (0..4).map(|i| a.spend_msg(0, 0, &format!("event {i}"), &set).unwrap().0).collect();
    let say = |m: &Msg| { let r = net.call(0, m).unwrap(); (r.head, r.f.get("sig").cloned()) };

    // an error: the temporary file cannot be opened. The old file stays, the relay works.
    std::fs::create_dir(&tmp).unwrap();
    let size = std::fs::metadata(&path).unwrap().len();
    assert!(Relay::tidy(&net.0[0]).is_err());
    assert_eq!(std::fs::metadata(&path).unwrap().len(), size);
    std::fs::remove_dir(&tmp).unwrap();

    let more = finals(&p, 1000, 240);
    let (done, part) = (std::sync::atomic::AtomicUsize::new(0), more.len() / 8 / 3);
    let (runs, first) = std::thread::scope(|s| {
        let hs: Vec<_> = (0..8).map(|k| {
            let (more, votes, net, done) = (&more, &votes, &net, &done);
            s.spawn(move || {
                // a busy relay says `503 BUSY`, the client retries
                let ask = |m: &Msg| loop {
                    let h = net.call(0, m).unwrap().head;
                    if !h.starts_with("503") { return h; }
                    std::thread::sleep(std::time::Duration::from_millis(5));
                };
                if k < 4 { ask(&votes[k]); }
                for (j, c) in more.iter().skip(k).step_by(8).enumerate() {
                    // writing spans at least two compactions: after each third one compaction is expected to finish
                    let t = std::time::Instant::now();
                    while done.load(std::sync::atomic::Ordering::SeqCst) < (j / part).min(2) {
                        assert!(t.elapsed().as_secs() < 60, "compaction makes no progress");
                        std::thread::sleep(std::time::Duration::from_millis(1));
                    }
                    assert_eq!(ask(c), "200 OK");
                }
            })
        }).collect();
        let (mut runs, mut first) = (0, None);
        while hs.iter().any(|h| !h.is_finished()) {
            let (old, new, _) = Relay::tidy(&net.0[0]).unwrap();
            first.get_or_insert((old, new));
            runs += 1;
            done.store(runs, std::sync::atomic::Ordering::SeqCst);
        }
        (runs, first.unwrap())
    });
    assert!(runs >= 2 && first.1 < first.0, "{runs} {first:?}");
    let before: Vec<_> = votes.iter().map(say).collect();
    assert_eq!(before.iter().filter(|x| x.0 == "200 ACK").count(), 1);
    // what is written after compaction is permanent too; an unfinished temporary file does no harm
    assert_eq!(net.call(0, &finals(&p, 5000, 1)[0]).unwrap().head, "200 OK");
    std::fs::write(&tmp, "half").unwrap();
    let v = view(&net, 0);
    let r = open();
    *net.0[0].lock().unwrap() = r;
    let w = view(&net, 0);
    let odd: Vec<_> = v.iter().zip(&w).enumerate().filter(|(_, (a, b))| a != b).map(|(i, (a, b))| format!("{i}: {a:.300}\n   -> {b:.300}")).take(4).collect();
    assert!(odd.is_empty(), "the compacted log built another state\n{}", odd.join("\n"));
    for s in &sets { s.upload(&net, &[0]); }
    assert_eq!(before, votes.iter().map(say).collect::<Vec<_>>());
    let _ = std::fs::remove_file(&tmp);
    std::fs::remove_file(&path).unwrap();
}
/// Inflates requests in every way the relay would accept: unknown fields, numbers padded with zeros, empty list items, fields of another kind.
struct Fat<'a>(&'a Mem, Mutex<std::collections::BTreeSet<String>>);
impl Net for Fat<'_> {
    fn call(&self, i: usize, m: &Msg) -> Option<Msg> {
        if i != 0 { return self.0.call(i, m); }
        let mut f = m.clone().with("padding", "z".repeat(9000));
        for k in ["zone", "now", "seq", "pub", "gen", "count"] { if let Ok(v) = m.get(k) { f = f.with(k, format!("{}{v}", "0".repeat(1500))); } }
        for k in ["z", "sigma"] { if let Some(v) = m.get(k).ok().filter(|_| m.get("kind") != Ok("ROLL")) { f = f.with(k, format!("{}{v}", ",".repeat(3000))); } }
        if m.head.starts_with("CERT") { for k in ["leaf", "l1", "nf", "r", "root", "split"] { if m.get(k).is_err() { f = f.with(k, "z".repeat(3000)); } } }
        assert!(f.encode().len() < MAX_MSG as usize);
        let a = self.0.call(i, &f)?;
        if a.head.starts_with("200") { self.1.lock().unwrap().insert(format!("{} {}", m.head.split(' ').next().unwrap(), m.get("kind").unwrap_or(""))); }
        Some(a)
    }
}
#[test]
fn padded_requests_do_not_grow_the_log_and_it_still_replays() {
    let mut a = client(100);
    a.unit = 3;
    let (mem, p) = net(4, 1, 3, &[a.clone()]);
    let path = std::env::temp_dir().join(format!("zkp-inflated-{}", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let open = || Relay::open(0, SigningKey::from_bytes(&[1; 32]), p.clone(), &path).unwrap();
    *mem.0[0].lock().unwrap() = open();
    let net = Fat(&mem, Default::default());
    let r = a.reserve(&net, &p, p.all()).unwrap();
    let set = a.shared_set(&net, &p, RESERVED, &[r]).unwrap().leaves;
    let long = "event".repeat(3000);
    let d = a.spend(&net, &p, 0, 0, &long, &set, &mut || ()).unwrap();
    a.finalize(&net, &p, &d).unwrap();
    let (mut b, mut c) = (join(), join());
    // garbage appended to a proof cannot be passed on with a certificate
    let mut slips = vec![];
    for i in 1..4 { let bill = b.invoice_in(&p, p.all()).unwrap(); slips.push(a.pay(&net, &p, 0, i, &bill, 3, &set, &mut || ()).unwrap()); }
    let junk = |k: &str| slips[0].clone().with(k, slips[0].get(k).unwrap().to_string() + &"ab".repeat(9000));
    assert_eq!(mem.call(1, &Msg { head: "CERT zkp://net/slot".into(), ..junk("split") }).unwrap().head, "403 BAD_SPLIT");
    for m in &slips { b.accept(&net, &p, m).unwrap(); }
    let paid: Vec<_> = b.inbox.iter().map(|x| x.1).collect();
    let bill = c.invoice();
    b.pass(&net, &p, paid[0], &bill, 3, &paid, &mut || ()).unwrap();
    b.claim(&net, &p, &paid).unwrap();
    let l = a.close(&net, &p, 0, &set);
    a.settle(&net, &p, 0, &set, &l).unwrap();
    let kinds: Vec<_> = net.1.lock().unwrap().iter().cloned().collect();
    for k in ["SPEND ", "PASS ", "CLAIM ", "ROLL ", "BURN ", "CERT PAID", "CERT FINAL", "CERT BATCH", "CERT CLAIM", "CERT ROLL", "CERT HEAD", "HEAD RESERVED"] { assert!(kinds.iter().any(|x| x == k), "{k}: {kinds:?}"); }
    // no line carries anything left from the padding; and no proof
    let text = std::fs::read_to_string(&path).unwrap();
    for part in text.split("\n\n") { assert!(part.len() < 2200, "{} {}", part.len(), &part[..300]); }
    assert!(!text.contains("zz") && !text.contains("padding") && !text.contains("eventevent") && !text.contains(",,"));
    // the same state is built: the spent slot is closed to other events, the payment passed on to collection; the account continues where it left off
    let was = mem.0[0].lock().unwrap().records();
    for _ in 0..2 {
        *mem.0[0].lock().unwrap() = open();
        assert_eq!(mem.0[0].lock().unwrap().records(), was);
        Relay::tidy(&mem.0[0]).unwrap();
    }
    a.resv[0].slots[0] = Slot::default();
    assert_eq!(heads(a.spend(&mem, &p, 0, 0, "other", &set, &mut || ()).err().unwrap()).matches("STATE_FORKED").count(), 4);
    a.resv[0].slots[0] = Slot::default();
    a.spend(&mem, &p, 0, 0, &long, &set, &mut || ()).unwrap(); // the same event can be repeated
    a.reserve(&mem, &p, p.all()).unwrap();
    std::fs::remove_file(&path).unwrap();
}
