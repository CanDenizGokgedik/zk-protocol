//! The anonymous priority token: moves a request ahead at a full relay, works once, cannot be transferred, does not give the person away.
use ed25519_dalek::SigningKey;
use std::{collections::HashSet, sync::{atomic::{AtomicBool, Ordering::Relaxed}, Mutex}, time::{Duration, Instant}};
use zkproto::{client::*, gate::*, relay::*, token::{self, *}, wire::*, zk};

/// A client that does not wait: tests look at the result of a spend, not its timing.
fn client(b: u64) -> Client { let mut c = Client::new(b); c.linger = std::time::Duration::ZERO; c }

struct Mem { r: Vec<Mutex<Relay>>, /** act as if full: a request without a token is refused */ full: AtomicBool, log: Mutex<Vec<(usize, Msg, String)>> }
impl Net for Mem {
    fn call(&self, i: usize, m: &Msg) -> Option<Msg> {
        let m = Msg::parse(&m.encode())?;
        let busy = self.full.load(Relaxed) && m.get("pass").is_err() && ["SPEND", "BURN", "CERT", "ROLL", "PASS"].contains(&m.head.split(' ').next().unwrap());
        let a = if busy { Msg::new("503 BUSY 64") } else { Relay::serve(&self.r[i], &m) };
        self.log.lock().unwrap().push((i, m, a.head.clone()));
        Msg::parse(&a.encode())
    }
}
fn keys() -> Vec<SigningKey> { (1..5).map(|i| SigningKey::from_bytes(&[i; 32])).collect() }
fn net(cs: &[Client]) -> (Mem, Params) {
    let sk = keys();
    let p = Params { n: 4, f: 1, q: 3, cap: 1 << zk::DEPTH, fee: 4, seals: None, tokens: sk.iter().map(token::public).collect(), keys: sk.iter().map(|k| k.verifying_key()).collect(), genesis: cs.iter().map(|c| (c.acct(), c.commitment())).collect() };
    (Mem { r: sk.into_iter().enumerate().map(|(i, k)| Mutex::new(Relay::new(i, k, p.clone()))).collect(), full: false.into(), log: Default::default() }, p)
}
fn passes(net: &Mem) -> Vec<(usize, Msg, String)> { net.log.lock().unwrap().iter().filter(|x| x.1.get("pass").is_ok()).cloned().collect() }

/// An account step earns tokens; payments pass with them while relays are full. No value the relay sees when issuing shows up when a token is used.
#[test]
fn a_step_earns_unlinkable_priority() {
    let mut a = client(100);
    let (net, p) = net(&[a.clone()]);
    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    assert_eq!(a.tokens.len(), BATCH);
    net.full.store(true, Relaxed);
    let d = a.spend(&net, &p, 0, 0, "event", &set, &mut || ()).unwrap();
    assert_eq!(a.tokens.len(), BATCH - 1);
    a.finalize(&net, &p, &d).unwrap();
    assert_eq!(a.tokens.len(), BATCH - 2);
    let used = passes(&net);
    // after the list is uploaded the same request is repeated with the same token
    assert_eq!(used.iter().filter(|x| x.1.head.starts_with("SPEND") && x.2 == "200 ACK").map(|x| x.0).collect::<HashSet<_>>().len(), 4);
    assert_eq!(used.iter().filter(|x| x.1.head.starts_with("SPEND")).map(|x| x.1.encode()).collect::<HashSet<_>>().len(), 4); // one content per relay
    // the same request shows the same token at four relays, different requests show different tokens
    let ids = |v: &str| used.iter().filter(|x| x.1.head.starts_with(v)).map(|x| x.1.get("pass").unwrap().split(',').nth(1).unwrap().to_string()).collect::<HashSet<_>>();
    assert_eq!((ids("SPEND").len(), ids("CERT").len(), ids("SPEND").intersection(&ids("CERT")).count()), (1, 1, 0));
    let log = net.log.lock().unwrap();
    let given: String = log.iter().filter(|x| x.1.head.starts_with("ROLL")).map(|x| x.1.encode()).collect();
    for x in &used { for v in x.1.get("pass").unwrap().split(',').skip(1) { assert!(!given.contains(v)); } }
    drop(log);
    // an account step passes with a token too; the certificate that follows does not show the same token
    a.reserve(&net, &p, p.all()).unwrap();
    let mut by = std::collections::HashMap::<String, HashSet<String>>::new();
    for x in passes(&net) { by.entry(x.1.get("pass").unwrap().split(',').nth(1).unwrap().into()).or_default().insert(x.1.head.clone() + x.1.get("proof").or(x.1.get("cert")).unwrap()); }
    assert!(by.len() == 3 && by.values().all(|v| v.len() == 1), "{by:?}");
    // without tokens the payment is stuck at a full relay; once it empties the same payment goes on
    a.tokens.clear();
    assert!(a.spend(&net, &p, 0, 1, "two", &set, &mut || ()).is_err());
    net.full.store(false, Relaxed);
    a.spend(&net, &p, 0, 1, "two", &set, &mut || ()).unwrap();
    // while there is room no token is spent or shown
    a.reserve(&net, &p, p.all()).unwrap();
    let (n, k) = (a.tokens.len(), passes(&net).len());
    a.spend(&net, &p, 0, 2, "three", &set, &mut || ()).unwrap();
    assert_eq!((a.tokens.len(), passes(&net).len()), (n, k));
}

/// A token works once, only with its own request, only in a near epoch; it cannot be made up.
#[test]
fn a_token_works_once_for_one_request() {
    let mut a = client(100);
    let (net, p) = net(&[a.clone()]);
    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    net.full.store(true, Relaxed);
    a.spend(&net, &p, 0, 0, "event", &set, &mut || ()).unwrap();
    let m = passes(&net).into_iter().find(|x| x.0 == 0).unwrap().1;
    let pass = m.get("pass").unwrap().to_string();
    let sk = keys();
    let till = || Till::new(&sk[0]);
    let t = till();
    assert_eq!((t.level(&Gate::new(2), &m, 0), t.level(&Gate::new(2), &m, 0)), (FIRST, effort(&m)));
    assert!(t.level(&Gate::new(2), &m, 0) < FIRST && effort(&m) >= WORK);
    let with = |v: String| { let mut x = m.clone(); x.f.insert("pass".into(), v); x };
    assert!(till().level(&Gate::new(2), &m.clone().with("nf", fr(7u64.into())), 0) < FIRST); // cannot be moved to another request
    assert!(Till::new(&sk[1]).level(&Gate::new(2), &m, 0) < FIRST); // another relay's
    for (now, ok) in [(0, true), (1, true), (2, false), (50, false)] { assert_eq!(till().level(&Gate::new(2), &m, now) == FIRST, ok, "{now}"); }
    let f: Vec<_> = pass.split(',').collect();
    for v in [format!("1,{},{}", f[1], f[2]), format!("0,{},{}", f[2], f[2]), format!("0,{},{}", f[1], f[1]), format!("0,{}", f[1]), "x".into(), "".into(), format!("0,{},{}", "zz".repeat(32), f[2])] { assert!(till().level(&Gate::new(2), &with(v.clone()), 0) < FIRST, "{v}"); }
    let time = |m: &Msg| { let (t, g) = (till(), Gate::new(2)); let s = Instant::now(); for _ in 0..200 { std::hint::black_box(t.level(&g, m, 0)); } s.elapsed() / 200 };
    let roll = net.log.lock().unwrap().iter().find(|x| x.1.head.starts_with("ROLL")).unwrap().1.clone();
    let s = Instant::now(); for _ in 0..50 { till().grant(&roll).unwrap(); }
    println!("cost to the relay: a made-up token {:.1?}, issuing 16 tokens {:.1?}", time(&with(format!("0,{},{}", f[1], f[1]))), s.elapsed() / 50);
    // an attempt with an invalid token does not use up a valid one; a token does not come back even after the record of an old epoch is deleted
    let t = till();
    assert!(t.level(&Gate::new(2), &with(format!("0,{},{}", f[1], f[1])), 0) < FIRST);
    assert_eq!(t.level(&Gate::new(2), &m, 0), FIRST);
    assert!(t.level(&Gate::new(2), &m, 1) < FIRST && t.level(&Gate::new(2), &m, 2) < FIRST);
}

/// A malicious relay can neither use a personal key nor change the answer; the other relays' tokens still work.
#[test]
fn a_relay_cannot_mark_its_tokens() {
    struct Bad<'a> { net: &'a Mem, how: usize }
    impl Net for Bad<'_> {
        fn call(&self, i: usize, m: &Msg) -> Option<Msg> {
            let mut a = self.net.call(i, m)?;
            if i != 0 || a.get("eval").is_err() { return Some(a); }
            let other = Till::new(&SigningKey::from_bytes(&[77; 32]));
            let (z, pf) = match self.how {
                0 => other.grant(m).unwrap(), // another key, a proof that is correct in itself
                1 => (other.grant(m).unwrap().0, a.get("dleq").unwrap().into()),
                2 => { let mut v: Vec<_> = a.get("eval").unwrap().split(',').map(String::from).collect(); v[15] = other.grant(m).unwrap().0.split(',').nth(15).unwrap().into(); (v.join(","), a.get("dleq").unwrap().into()) } // only the last one is marked
                3 => { let mut v: Vec<_> = a.get("eval").unwrap().split(',').map(String::from).collect(); v.swap(0, 1); (v.join(","), a.get("dleq").unwrap().into()) }
                4 => { let x = m.clone().with("tblind", m.get("tblind").unwrap()).with("tperiod", "1"); Till::new(&keys()[0]).grant(&x).unwrap() } // another epoch
                _ => ("00".into(), "00".into()),
            };
            a.f.insert("eval".into(), z); a.f.insert("dleq".into(), pf);
            Some(a)
        }
    }
    for how in 0..6 {
        let mut a = client(100);
        let (net, p) = net(&[a.clone()]);
        let set = [a.reserve(&Bad { net: &net, how }, &p, p.all()).unwrap()];
        assert_eq!(a.tokens.len(), BATCH);
        net.full.store(true, Relaxed);
        a.spend(&net, &p, 0, 0, "event", &set, &mut || ()).unwrap(); // 1, 2, 3 are enough
        assert_eq!(passes(&net).iter().map(|x| x.0).collect::<HashSet<_>>(), [1, 2, 3].into(), "{how}");
    }
}

/// Tokens are given only for a new and valid step, at most `TIMES` per account and epoch.
#[test]
fn tokens_are_granted_only_for_new_steps() {
    let mut a = client(1000);
    let (net, p) = net(&[a.clone()]);
    for r in &net.r { r.lock().unwrap().rate.0 = 100; }
    let grants = || net.log.lock().unwrap().iter().filter(|x| x.0 == 0 && x.1.head.starts_with("ROLL")).map(|x| x.1.clone()).collect::<Vec<_>>();
    a.reserve(&net, &p, p.all()).unwrap();
    let m = grants().pop().unwrap();
    let again = net.call(0, &m).unwrap(); // the same step, even with a new blinding
    assert!(again.head == "200 ACK" && again.get("eval").is_err());
    let n = a.tokens.len();
    for i in 1..=TIMES as usize { a.reserve(&net, &p, p.all()).unwrap(); assert_eq!(a.tokens.len(), (n + BATCH * i.min(TIMES as usize - 1)).min(8 * BATCH)); }
    a.tokens.clear();
    a.reserve(&net, &p, p.all()).unwrap(); // the epoch's allowance is used up
    assert!(a.tokens.is_empty());
    for r in &net.r { r.lock().unwrap().advance(1); }
    a.sync(&net, &p).unwrap();
    a.tokens.clear();
    a.reserve(&net, &p, p.all()).unwrap();
    assert!(a.tokens.len() == BATCH && a.tokens.iter().all(|t| t.period == 1));
}

/// Under a flood of invalid requests with heavy stamps: a request with a token goes to the front, a stamped one waits or is refused.
#[test]
fn a_flood_of_heavy_stamps_does_not_delay_token_holders() {
    let g = Gate::new(2);
    let stop = AtomicBool::new(false);
    let (mut tok, mut pow) = (vec![], vec![]);
    std::thread::scope(|s| {
        // 300 attackers, with more work than a client would do; each request costs 2 ms
        for _ in 0..300 { s.spawn(|| while !stop.load(Relaxed) { if let Ok(_p) = g.enter(MAX_WORK + 2) { std::thread::sleep(Duration::from_millis(2)); } }); }
        std::thread::sleep(Duration::from_millis(300));
        for (level, out, k) in [(FIRST, &mut tok, 50), (MAX_WORK, &mut pow, 2)] { for _ in 0..k { let t = Instant::now(); let ok = g.enter(level).is_ok(); out.push((ok, t.elapsed())); } }
        stop.store(true, Relaxed);
    });
    tok.sort_by_key(|x| x.1);
    println!("under the flood: with token median {:.1?}, worst {:.1?}; with stamp {pow:.1?}", tok[25].1, tok[49].1);
    assert!(tok.iter().all(|x| x.0) && tok[25].1 < Duration::from_millis(50));
    assert!(pow.iter().all(|x| !x.0));
}

/// `PASS`, which someone without an account can do too, shows no token.
#[test]
fn passing_a_note_never_shows_a_token() {
    let mut a = client(100);
    let (net, p) = net(&[a.clone()]);
    let set = [a.reserve(&net, &p, p.all()).unwrap()];
    let bill = a.invoice_in(&p, p.all()).unwrap();
    let s = a.pay(&net, &p, 0, 0, &bill, 1, &set, &mut || ()).unwrap();
    a.accept(&net, &p, &s).unwrap();
    let l = a.inbox[0].1;
    let all = [l];
    a.prepare_pass(l, &all).unwrap();
    assert!(!a.tokens.is_empty());
    net.full.store(true, Relaxed);
    let x = a.invoice();
    assert!(a.pass(&net, &p, l, &x, 1, &all, &mut || ()).is_err());
    assert!(passes(&net).iter().all(|x| !x.1.head.starts_with("PASS")));
    net.full.store(false, Relaxed);
    a.pass(&net, &p, l, &x, 1, &all, &mut || ()).unwrap();
}
