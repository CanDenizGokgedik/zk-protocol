//! General programs (`RUN`): circuits other than payment, one-time use, separation of programs, reopening.
use ark_bn254::Fr;
use ed25519_dalek::SigningKey;
use std::sync::{Mutex, OnceLock};
use zkproto::{apps::*, client::*, relay::*, run::{self, Program}, wire::*, zk};

struct Mem(Vec<Mutex<Relay>>);
impl Net for Mem { fn call(&self, i: usize, m: &Msg) -> Option<Msg> { Some(Relay::serve(&self.0[i], m)) } }
/// A user who reaches only the relays in the mask `on`.
struct Only<'a>(&'a Mem, u64);
impl Net for Only<'_> { fn call(&self, i: usize, m: &Msg) -> Option<Msg> { if self.1 >> i & 1 == 1 { self.0.call(i, m) } else { None } } }

fn key(i: usize) -> SigningKey { SigningKey::from_bytes(&[i as u8 + 1; 32]) }
fn params() -> Params { Params { n: 4, f: 1, q: 3, cap: 1 << zk::DEPTH, fee: 4, seals: None, tokens: vec![], keys: (0..4).map(|i| key(i).verifying_key()).collect(), genesis: Default::default() } }
fn net(p: &Params) -> Mem { Mem((0..4).map(|i| Mutex::new(Relay::new(i, key(i), p.clone()))).collect()) }
fn poll() -> &'static Program { static P: OnceLock<Program> = OnceLock::new(); P.get_or_init(|| Program::new(Vote::empty())) }
fn why<T>(r: Result<T, Fail>) -> String { r.err().expect("should have been refused").0.iter().map(|m| m.head.clone()).collect::<Vec<_>>().join(";") }

fn voter(who: u64, group: &[Fr], poll: u64, until: u64, choice: u64) -> Vote {
    let sk = Fr::from(who);
    let at = group.iter().position(|l| *l == member(sk)).unwrap();
    let (root, path) = zk::tree(group, Some(at));
    Vote { sk, path, root, poll: poll.into(), until, choice: choice.into() }
}
fn cast(net: &dyn Net, p: &Params, g: &Program, v: &Vote) -> Result<Msg, Fail> {
    run::run(net, p, &g.vk, &zk::prove(&g.keys, v.clone()), v.until, &v.nul(), &v.data())
}
fn group() -> Vec<Fr> { (1..=5).map(|i| member(i.into())).collect() }

#[test]
fn members_vote_once_without_saying_who_they_are() {
    let (p, g) = (params(), group());
    let net = net(&p);
    let mut box_ = vec![];
    for (who, choice) in [(1, 7), (2, 7), (3, 9)] { box_.push(cast(&net, &p, poll(), &voter(who, &g, 50, 4, choice)).unwrap()); }
    // the same vote can be repeated, a count takes one mark once; a second, different vote is refused
    box_.push(cast(&net, &p, poll(), &voter(1, &g, 50, 4, 7)).unwrap());
    assert_eq!(why(cast(&net, &p, poll(), &voter(1, &g, 50, 4, 9))).matches("409 ALREADY_USED").count(), 4);
    let mut tally = std::collections::BTreeMap::new();
    for m in &box_ {
        let c = run::check(&p, m).unwrap();
        assert_eq!((c.program.clone(), c.until, c.data[..2].to_vec()), (poll().id(), 4, vec![zk::tree(&g, None).0, 50.into()]));
        tally.insert(fr(c.nul[0]), c.data[2]);
    }
    assert_eq!(tally.values().filter(|c| **c == Fr::from(7)).count(), 2);
    assert_eq!(tally.len(), 3);
    // the vote in another poll is free and its mark differs; a non-member cannot make a proof
    let other = voter(1, &g, 51, 4, 9);
    assert_ne!(other.nul(), voter(1, &g, 50, 4, 9).nul());
    cast(&net, &p, poll(), &other).unwrap();
    let fake = Vote { sk: 99.into(), ..voter(1, &g, 50, 4, 9) };
    let bad = std::panic::catch_unwind(|| zk::prove(&poll().keys, fake.clone())).ok();
    if let Some(proof) = bad { assert!(why(run::run(&net, &p, &poll().vk, &proof, 4, &fake.nul(), &fake.data())).contains("403 INVALID_PROOF")); }
    assert!(net.0.iter().all(|r| r.lock().unwrap().runs() == 4));
}

#[test]
fn age_is_proven_without_the_birth_year() {
    let p = params();
    let net = net(&p);
    let g = Program::new(Age::empty());
    let cards = [card(member(5.into()), 1990), card(member(6.into()), 2015)];
    let show = |i: usize, sk: u64, born, limit, ask: u64| { let (root, path) = zk::tree(&cards, Some(i)); Age { sk: sk.into(), born, path, root, limit, ask: ask.into(), until: 1 } };
    let a = show(0, 5, 1990, 2008, 777);
    let pf = zk::prove(&g.keys, a.clone());
    let m = run::run(&net, &p, &g.vk, &pf, 1, &[], &a.data()).unwrap();
    assert_eq!(run::check(&p, &m).unwrap().data, a.data());
    assert!(!m.encode().contains(&fr(1990u64.into())) && !m.encode().contains(&fr(cards[0])));
    assert!(net.0.iter().all(|r| r.lock().unwrap().runs() == 0)); // a program without marks leaves no trace at the relay
    // a proof cannot be moved to another question or another limit
    for d in [vec![a.root, 2008.into(), 778.into()], vec![a.root, 2000.into(), 777.into()]] { assert!(why(run::run(&net, &p, &g.vk, &pf, 1, &[], &d)).contains("403 INVALID_PROOF")); }
    assert!(why(run::run(&net, &p, &g.vk, &pf, 2, &[], &a.data())).contains("403 INVALID_PROOF"));
    let young = show(1, 6, 2015, 2008, 777);
    if let Ok(pf) = std::panic::catch_unwind(|| zk::prove(&g.keys, young.clone())) { assert!(why(run::run(&net, &p, &g.vk, &pf, 1, &[], &young.data())).contains("403 INVALID_PROOF")); }
}

/// Theorem 5: even if a malicious relay signs both and the honest ones are split, at most one certificate per mark.
#[test]
fn split_votes_never_give_two_results() {
    let (p, g) = (params(), group());
    let (a, b) = (voter(1, &g, 1, 4, 1), voter(1, &g, 1, 4, 2));
    std::thread::scope(|s| for mask in 0..16u64 {
        let (p, a, b) = (&p, &a, &b);
        s.spawn(move || {
            let net = net(p);
            net.0[0].lock().unwrap().evil = true;
            let one = cast(&Only(&net, mask | 1), p, poll(), a).is_ok();
            let two = cast(&net, p, poll(), b).is_ok();
            assert!(!(one && two), "{mask:b}");
            // repeating does not spoil the first
            if one { assert!(cast(&net, p, poll(), a).is_ok()); }
        });
    });
}

#[test]
fn programs_cannot_touch_each_other_or_crash_a_relay() {
    let (p, g) = (params(), group());
    let net = net(&p);
    // another setup of the same circuit is another program: even if its maker forges proofs, its marks are separate
    let other = Program::new(Vote::empty());
    let v = voter(1, &g, 1, 4, 1);
    let m = cast(&net, &p, &other, &v).unwrap();
    cast(&net, &p, poll(), &Vote { choice: 2.into(), ..v.clone() }).unwrap();
    assert!(run::check(&p, &m.clone().with("program", poll().id())).is_err()); // the certificate is bound to the program
    assert!(run::check(&p, &m.clone().with("until", "5")).is_err() && run::check(&p, &m.with("data", "")).is_err());

    let pf = zk::prove(&poll().keys, v.clone());
    let msg = |vk: &[u8], until: String, nul: &[Fr]| Msg::new(&format!("RUN zkp://net/{}", run::id(vk))).with("vk", hex(vk)).with("proof", hex(&pf)).with("until", until).with("nul", frs(nul)).with("data", frs(&v.data()));
    let say = |m: &Msg| { let h = net.call(1, m).unwrap().head; assert_eq!(net.call(1, &Msg::new("DESCRIBE x")).unwrap().head, "200 OK"); h };
    let vk = &poll().vk;
    assert_eq!(say(&msg(vk, u64::MAX.to_string(), &v.nul())), "425 TOO_FAR 63"); // an overflow does not bring down the relay
    assert_eq!(say(&msg(vk, "64".into(), &v.nul())), "425 TOO_FAR 63");
    assert_eq!(say(&msg(vk, "4".into(), &[v.nul(), v.nul()].concat())), "400 REPEATED_NUL");
    assert_eq!(say(&msg(vk, "4".into(), &[])), "403 INVALID_PROOF"); // the number of inputs does not match
    assert_eq!(say(&msg(vk, "4".into(), &(0..9u64).map(Fr::from).collect::<Vec<_>>())), "400 TOO_MANY_INPUTS");
    assert_eq!(say(&msg(&vec![7; run::MAX_VK + 1], "4".into(), &v.nul())), "400 VK_TOO_LONG");
    assert_eq!(say(&Msg { head: "RUN zkp://net/other".into(), ..msg(vk, "4".into(), &v.nul()) }), "400 WRONG_PROGRAM");
    let mut evil = vec![vec![], vec![0; 400], vec![255; 400], vk[..vk.len() - 1].to_vec()];
    for i in [0, 40, 100, 200, vk.len() - 70, vk.len() - 1] { let mut b = vk.clone(); b[i] ^= 1; evil.push(b); }
    let mut huge = vk.clone(); // length field: promises 2^63 inputs
    let at = vk.len() - 8 - 32 * 6;
    huge[at..at + 8].copy_from_slice(&(1u64 << 63).to_le_bytes());
    evil.push(huge);
    for b in evil { assert_eq!(say(&msg(&b, "4".into(), &v.nul())), "403 INVALID_PROOF"); }

    // when the space for marks is full only RUN stops; what was approved can be repeated
    net.0[1].lock().unwrap().max_runs = 2;
    let full = voter(2, &g, 1, 4, 1);
    let r = Msg { ..msg(vk, "4".into(), &full.nul()) }.with("proof", hex(&zk::prove(&poll().keys, full.clone()))).with("data", frs(&full.data()));
    assert_eq!(say(&r), "507 RUNS_FULL");
    cast(&net, &p, &other, &v).unwrap();
}

#[test]
fn votes_survive_restart_and_disappear_after_the_deadline() {
    let (p, g) = (params(), group());
    let net = net(&p);
    let path = std::env::temp_dir().join(format!("zkp-run-{}", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let open = || Relay::open(1, key(1), p.clone(), &path).unwrap();
    *net.0[1].lock().unwrap() = open();
    let (a, b, later) = (voter(1, &g, 1, 4, 1), voter(1, &g, 1, 4, 2), voter(2, &g, 2, 40, 1));
    for v in [&a, &later] { cast(&net, &p, poll(), v).unwrap(); }
    let text = std::fs::read_to_string(&path).unwrap();
    assert!(text.matches("RAN ").count() == 2 && !text.contains("proof")); // proof and key are never written
    // excess in the request does not reach the disk
    let raw = |v: &Vote, pad: usize| Msg::new(&format!("RUN zkp://net/{}", poll().id())).with("vk", hex(&poll().vk)).with("proof", hex(&zk::prove(&poll().keys, v.clone()))).with("until", v.until.to_string()).with("nul", frs(&v.nul())).with("data", frs(&v.data())).with("padding", "z".repeat(pad));
    assert_eq!(net.call(1, &raw(&voter(3, &g, 1, 4, 1), 50_000)).unwrap().head, "200 ACK");
    assert!(std::fs::metadata(&path).unwrap().len() < text.len() as u64 + 400);
    // full lines of v0.63 and earlier are read and shortened too
    std::fs::write(&path, zkproto::chain::Chain::default().open(text.into_bytes()).unwrap() + &raw(&voter(3, &g, 1, 4, 1), 0).encode()).unwrap();
    *net.0[1].lock().unwrap() = open();
    let long = std::fs::metadata(&path).unwrap().len();
    assert!(long < 1500, "{long}");
    Relay::tidy(&net.0[1]).unwrap();
    let text = std::fs::read_to_string(&path).unwrap();
    assert!(text.matches("RAN ").count() == 3 && !text.contains("proof"));
    // a shortened line cannot be sent from the network
    assert_eq!(net.call(1, &Msg::new("RAN x").with("until", "4").with("marks", "").with("x", "")).unwrap().head, "405 UNKNOWN_COMMAND");
    for _ in 0..2 {
        let r = open();
        *net.0[1].lock().unwrap() = r;
        assert_eq!(net.0[1].lock().unwrap().runs(), 3);
        assert_eq!(why(cast(&net, &p, poll(), &b)).matches("409").count(), 4);
        cast(&net, &p, poll(), &a).unwrap();
    }
    for r in &net.0 { r.lock().unwrap().advance(4 + GRACE); }
    assert_eq!(net.0[1].lock().unwrap().runs(), 3); // still there exactly at the limit
    for r in &net.0 { r.lock().unwrap().advance(5 + GRACE); }
    assert_eq!(net.0[1].lock().unwrap().runs(), 1);
    for v in [&a, &b] { assert_eq!(why(cast(&net, &p, poll(), v)).matches("410 OLD_EPOCH").count(), 4); } // a deleted mark cannot be reused
    let r = open();
    *net.0[1].lock().unwrap() = r;
    assert_eq!(net.0[1].lock().unwrap().runs(), 1);
    assert_eq!(why(cast(&net, &p, poll(), &b)).matches("410 OLD_EPOCH").count(), 4);
    std::fs::remove_file(&path).unwrap();
}

/// A relay whose space for marks is half full: a new result carries a payment bound to it that nobody can collect.
#[test]
fn a_crowded_table_charges_for_new_marks() {
    let mut a = Client::new(100);
    let p = Params { genesis: [(a.acct(), a.commitment())].into(), ..params() };
    let net = net(&p);
    a.unit = 8;
    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    let full = |k: usize| for r in &net.0 { r.lock().unwrap().free_runs = k; };
    full(1);
    let g = group();
    let all: Vec<_> = (1..=4).map(|k| { let v = voter(k, &g, 1, 4, k); let c = run::Claimed { program: poll().id(), until: 4, nul: v.nul(), data: v.data(), once: vec![] }; let pf = zk::prove(&poll().keys, v.clone()); (v, c, pf) }).collect();
    let runs = || net.0.iter().map(|r| r.lock().unwrap().runs()).collect::<Vec<_>>();
    let vk = &poll().vk;
    let msg = |i: usize, fee: &str| all[i].1.put(Msg::new(&format!("RUN zkp://net/{}", poll().id()))).with("vk", hex(vk)).with("proof", hex(&all[i].2)).with("fee", fee);
    let say = |i: usize, fee: &str| net.call(0, &msg(i, fee)).unwrap().head;
    // free while there is room: no slot is used
    a.run(&net, &p, &all[0].1, vk, &all[0].2, &[], (0, 0), &set).unwrap();
    assert!(!a.resv[0].slots[0].used && runs() == [1; 4]);
    assert_eq!(why(cast(&net, &p, poll(), &all[1].0)).matches("402 FEE 4").count(), 4);
    // no fee is asked from someone who already voted
    let twice = voter(1, &g, 1, 4, 9);
    assert_eq!(why(cast(&net, &p, poll(), &twice)).matches("409 ALREADY_USED").count(), 4);
    // a lying relay cannot force a fee: one relay is down, one always asks for a fee
    struct Liar<'a>(&'a Mem);
    impl Net for Liar<'_> { fn call(&self, i: usize, m: &Msg) -> Option<Msg> { match i { 0 => None, 1 if m.head.starts_with("RUN") => Some(Msg::new("402 FEE 1")), _ => self.0.call(i, m) } } }
    full(9);
    assert_eq!(why(a.run(&Liar(&net), &p, &all[3].1, vk, &all[3].2, &[], (0, 0), &set)), "402 FEE 1");
    assert!(!a.resv[0].slots[0].used);
    full(1);
    // with a fee
    let doc = a.run(&net, &p, &all[1].1, vk, &all[1].2, &[], (0, 0), &set).unwrap();
    assert_eq!(run::check(&p, &doc).unwrap(), all[1].1);
    assert!(a.resv[0].slots[0].used && runs() == [2, 2, 3, 3]);
    a.run(&net, &p, &all[1].1, vk, &all[1].2, &[], (0, 1), &set).unwrap(); // repeating an approved result is free
    assert!(!a.resv[0].slots[1].used);
    // the fee certificate: cannot be moved to another result; too small an amount, a wrong opening, too few signatures and a bad split are refused
    let slip = |a: &mut Client, i: usize, k: usize, amount: u64| { let b = fr(all[i].1.fee_bill()); a.pay(&net, &p, 0, k, &b, amount, &set, &mut || ()).unwrap() };
    let good = slip(&mut a, 2, 1, 4);
    let fee = |m: &Msg| run::fee_text(m).unwrap();
    let other = slip(&mut a, 1, 0, 4);
    assert_eq!(say(2, &fee(&other)), "402 FEE 4");
    let low = slip(&mut a, 2, 2, 3);
    assert_eq!(say(2, &fee(&low)), "402 FEE 4");
    for bad in ["", "zz", "00", &hex(b"FEE\n\n")] { let h = say(2, bad); assert!(h.starts_with("40"), "{h}"); }
    assert_eq!(say(2, &fee(&good.clone().with("blind", fr(5u64.into())))), "402 FEE 4");
    let weak = good.get("cert").unwrap().split(',').take(2).collect::<Vec<_>>().join(",");
    assert_eq!(say(2, &fee(&good.clone().with("cert", weak))), "403 BAD_FEE");
    assert_eq!(say(2, &fee(&good.clone().with("split", low.get("split").unwrap()))), "403 BAD_FEE");
    assert_eq!(say(2, &fee(&good.clone().with("zone", "3"))), "403 BAD_FEE");
    // one used mark, one new: the result cannot pass anyway, no fee is asked
    let both = |fee: &str| { let mut c = all[0].1.clone(); c.nul.push(5u64.into()); c.data[2] = 9u64.into(); c.put(Msg::new(&format!("RUN zkp://net/{}", poll().id()))).with("vk", hex(vk)).with("proof", hex(&all[0].2)).with("fee", fee) };
    assert_eq!(net.call(0, &both("")).unwrap().head, "403 INVALID_PROOF");
    // nor when there is no room at all
    for r in &net.0 { r.lock().unwrap().max_runs = 2; }
    assert_eq!(say(2, ""), "507 RUNS_FULL");
    for r in &net.0 { r.lock().unwrap().max_runs = 99; }
    // under load the signatures of a fee certificate are not checked without work either
    let gate = net.0[0].lock().unwrap().gate.clone();
    let mut held = vec![];
    while gate.free() > 0 { held.push(gate.enter(18).unwrap()); }
    let unseen = good.get("cert").unwrap().replace('=', "=0");
    let h = say(2, &fee(&good.clone().with("cert", unseen)));
    assert!(h.starts_with("503 BUSY"), "{h}");
    drop(held);
    assert_eq!(runs(), [2, 2, 3, 3]);
    assert_eq!(say(2, &fee(&good)), "200 ACK");
    // no fee is asked when replaying from the log
    a.run(&net, &p, &all[2].1, vk, &all[2].2, &[], (0, 1), &set).unwrap();
    // accounting: the fees burned are exactly 4 + 4 (and 3 in the trial); the change comes back
    let paid: Vec<_> = a.inbox.iter().map(|x| x.1).collect();
    assert_eq!(a.claim(&net, &p, &paid).unwrap(), 4 + 4 + 5);
    let l = a.close(&net, &p, 0, &set);
    a.settle(&net, &p, 0, &set, &l).unwrap();
    assert_eq!(a.b, 100 - 4 - 4 - 3);
}

#[test]
fn a_paid_mark_survives_restart() {
    let mut a = Client::new(100);
    let p = Params { genesis: [(a.acct(), a.commitment())].into(), ..params() };
    let net = net(&p);
    a.unit = 8;
    let path = std::env::temp_dir().join(format!("zkp-fee-{}", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let open = || Relay::open_with(1, key(1), p.clone(), &path, 0).unwrap();
    for (i, r) in net.0.iter().enumerate() { if i == 1 { *r.lock().unwrap() = open(); } r.lock().unwrap().free_runs = 0; }
    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    let (g, v) = (group(), voter(1, &group(), 1, 4, 1));
    let c = run::Claimed { program: poll().id(), until: 4, nul: v.nul(), data: v.data(), once: vec![] };
    a.run(&net, &p, &c, &poll().vk, &zk::prove(&poll().keys, v.clone()), &[], (0, 0), &set).unwrap();
    // a result accepted for free while the limit was high is not forgotten when it drops
    for r in &net.0 { r.lock().unwrap().free_runs = 9; }
    cast(&net, &p, poll(), &voter(2, &g, 1, 4, 1)).unwrap();
    // the old version's full line is replayed without a fee too
    let o = voter(3, &g, 1, 4, 1);
    let line = Msg::new(&format!("RUN zkp://net/{}", poll().id())).with("vk", hex(&poll().vk)).with("proof", "00").with("until", "4").with("nul", frs(&o.nul())).with("data", frs(&o.data()));
    std::fs::write(&path, zkproto::chain::read(&path).unwrap().text + &line.encode()).unwrap(); // old files have no line hashes either
    for _ in 0..2 {
        *net.0[1].lock().unwrap() = open();
        assert_eq!(net.0[1].lock().unwrap().runs(), 3);
        cast(&net, &p, poll(), &v).unwrap(); // the mark stays: no new fee is asked
        assert!(why(cast(&net, &p, poll(), &voter(1, &g, 1, 4, 2))).contains("409 ALREADY_USED"));
        Relay::tidy(&net.0[1]).unwrap();
    }
    let _ = std::fs::remove_file(&path);
}
