//! The payment network: separate relays, a wallet on disk, interrupted commands.
use ed25519_dalek::SigningKey;
use std::{net::TcpListener, path::{Path, PathBuf}, sync::{Arc, Mutex}};
use zkproto::{attest::{card, uncard}, cash::*, client::{Fail, Net}, node::Hidden, relay::*, wire::*, zk};

struct Dir(PathBuf);
impl Drop for Dir { fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); } }
fn dir(n: &str) -> Dir { let d = std::env::temp_dir().join(format!("zkp-cash-{n}-{}", std::process::id())); let _ = std::fs::remove_dir_all(&d); std::fs::create_dir(&d).unwrap(); Dir(d) }
fn key(i: usize) -> SigningKey { SigningKey::from_bytes(&[i as u8 + 1; 32]) }
/// A network of 4 relays; `up`: those running.
fn net(d: &Path, up: usize, accounts: &[String]) -> Cash { sized(d, 4, up, accounts) }
fn sized(d: &Path, n: usize, up: usize, accounts: &[String]) -> Cash {
    let ls: Vec<_> = (0..n).map(|_| TcpListener::bind("127.0.0.1:0").unwrap()).collect();
    let at: Vec<_> = ls.iter().enumerate().map(|(i, l)| format!("{}@{}", card(&key(i)), l.local_addr().unwrap())).collect();
    let c = Cash::parse(&Cash::text(1, zkproto::web::today(), &at, accounts).unwrap()).unwrap();
    for (i, l) in ls.into_iter().enumerate().take(up) { let (c, log) = (c.clone(), d.join(format!("log{i}"))); std::thread::spawn(move || relay(c, key(i), &log, l).unwrap()); }
    c
}
fn at_old(d: &Path) -> PathBuf { d.join("old") }
/// The part of a certificate that does not change when it is proven again
fn same(m: &[Msg]) -> String { m.iter().map(|m| m.clone().with("split", "").encode()).collect() }
fn open(at: &Path, c: &Cash) -> Purse { let mut p = Purse::open(at, c).unwrap(); p.direct = true; p.sync(c).unwrap(); p }
fn hidden(at: &Path, c: &Cash) -> Purse { let mut p = Purse::open(at, c).unwrap(); p.sync(c).unwrap(); p }

/// The whole way: collateral, payment, collection, a receiver without an account spending again, releasing the collateral. Every command opens the wallet from disk; one relay is down.
#[test]
fn money_moves_between_wallets_on_disk() {
    let d = dir("path");
    let (a, b, s) = (d.0.join("alice"), d.0.join("bob"), d.0.join("shop"));
    let acc = Purse::create(&a, 1000).unwrap().unwrap();
    for x in [&b, &s] { assert!(Purse::create(x, 0).unwrap().is_none()); }
    assert!(Purse::create(&a, 5).is_err()); // an existing wallet is not overwritten
    let c = net(&d.0, 3, &[acc]);
    assert!(!c.net.p.seals.as_ref().unwrap().lists); // relays keep no shared list
    assert_eq!(open(&a, &c).lock(&c, 1).unwrap(), 255);
    assert!(open(&b, &c).lock(&c, 1).unwrap_err().contains("you have no account yet"));
    let bill = open(&b, &c).bill(&c).unwrap();
    // new collateral rests and a waiting payment leaves no trace; the signature is in the wallet file and is not requested again on reopening
    let before = Purse::read(&a).unwrap().1;
    assert!(open(&a, &c).pay(&c, &bill, 20, false).unwrap_err().contains("--hurry"));
    let w = Purse::read(&a).unwrap().1;
    assert!(w.bills.is_empty() && w.resv[0].slots.iter().all(|s| !s.used) && w.seals.len() == 1 && w.seals == before.seals);
    let slip = open(&a, &c).pay(&c, &bill, 20, true).unwrap(); // a right worth 32; 12 change
    assert!(open(&s, &c).take(&c, &slip).unwrap_err().contains("does not belong to one of your requests"));
    assert!(open(&b, &c).take(&c, &[slip[0].clone().with("amount", "21")]).is_err());
    assert_eq!(open(&b, &c).take(&c, &slip).unwrap(), 20);
    assert!(open(&b, &c).take(&c, &slip).unwrap_err().contains("already received"));
    // a repeated payment gives the same certificate and burns no second right; another amount is refused
    let left = |p: &Purse| p.c.resv[0].slots.iter().filter(|s| !s.used).count();
    let mut w = open(&a, &c);
    assert_eq!((left(&w), same(&w.pay(&c, &bill, 20, false).unwrap()), left(&w)), (7, same(&slip), 7));
    assert!(w.pay(&c, &bill, 21, false).unwrap_err().contains("only be repeated with the same amount"));
    assert_eq!(w.c.inbox.iter().map(|x| x.0.a).collect::<Vec<_>>(), [12]);
    drop(w);
    // a receiver without an account spends the received money: waiting is the default and refuses without sending anything
    let bill = open(&s, &c).bill(&c).unwrap();
    assert!(open(&b, &c).pay(&c, &bill, 15, false).unwrap_err().contains("--hurry"));
    assert!(open(&b, &c).c.bills.is_empty());
    let slip = open(&b, &c).pay(&c, &bill, 15, true).unwrap();
    assert_eq!(open(&s, &c).take(&c, &slip).unwrap(), 15);
    assert_eq!(open(&b, &c).pay(&c, &bill, 15, false).map(|m| same(&m)).unwrap(), same(&slip)); // a payment already on its way is repeated without waiting
    // collection: the account is opened, a fee of 4 units is burned
    assert_eq!(open(&s, &c).collect(&c).unwrap(), 11);
    { let w = open(&s, &c); assert_eq!((w.c.b, w.c.fresh), (11, false)); }
    // the rest of collateral counts from the moment it was signed; handling received money does not reset it
    {
        let mut w = open(&a, &c);
        let l = w.c.inbox[0].1;
        w.lock(&c, 1).unwrap();
// the random wait may have ended in the middle of the test (one in ~10,000): zero passes too, and it would not be zero had the counter been reset
        let falls = |w: &Purse| { let x = w.c.rests(1); std::thread::sleep(std::time::Duration::from_millis(20)); let y = w.c.rests(1); assert!(y < x || y.is_zero(), "{x:?} -> {y:?}"); true };
        assert!(falls(&w));
        w.c.prepare_pass(l, &[]).unwrap();
        assert!(falls(&w));
    }
    // the collateral is released: 255 - 32; the change is collected
    assert_eq!(open(&a, &c).free(&c).unwrap(), 223 + 255); // two collaterals at once
    assert_eq!(open(&a, &c).collect(&c).unwrap(), 12);
    let w = open(&a, &c);
    assert_eq!((w.c.b, w.show().contains("balance: 980")), (980, true)); // 1000 - 20
}

/// At every irreversible request to a relay the wallet file already contains that request. If the process dies at that very moment the wallet on disk completes the same operation.
#[test]
fn the_wallet_is_on_disk_before_anything_is_sent() {
    struct Spy { r: Vec<Mutex<Relay>>, at: PathBuf, seen: Mutex<Vec<String>>, dead: Mutex<Option<&'static str>> }
    impl Net for Spy {
        fn call(&self, i: usize, m: &Msg) -> Option<Msg> {
            let k = m.head.split(' ').next().unwrap();
            if ["SPEND", "PASS", "ROLL", "CLAIM", "BURN"].contains(&k) {
                let c = Purse::read(&self.at).unwrap().1;
                let ok = match k {
                    "ROLL" | "CLAIM" => c.pending.is_some_and(|s| s.m.get("new") == m.get("new") && s.m.get("seq") == m.get("seq")),
                    "SPEND" => c.resv.iter().flat_map(|r| &r.slots).any(|s| s.event.as_deref() == m.get("event").ok()),
                    "PASS" => c.passes.values().any(|x| x.event.as_deref() == m.get("event").ok()) && c.inbox.is_empty(),
                    _ => c.resv[0].slots.iter().all(|s| s.used) && c.resv[0].slots.iter().any(|s| s.burning),
                };
                assert!(ok, "{k} was sent while not on disk");
                self.seen.lock().unwrap().push(k.into());
            }
            let a = Relay::serve(&self.r[i], m);
            if *self.dead.lock().unwrap() == Some(k) { None } else { Some(a) } // the relay processed it, the answer was lost on the way
        }
    }
    let d = dir("log");
    let (at, bt) = (d.0.join("a"), d.0.join("b"));
    let acc = Purse::create(&at, 1000).unwrap().unwrap();
    Purse::create(&bt, 0).unwrap();
    // only for the network file; the relays are in-process
    let cash = net(&d.0, 0, &[acc]);
    let p = cash.net.p.clone();
    let mut y = Spy { r: (0..4).map(|i| Mutex::new(Relay::new(i, key(i), p.clone()))).collect(), at: at.clone(), seen: Default::default(), dead: Default::default() };
    // `cut`: answers are lost and the process dies (memory is dropped); then it opens from disk and repeats the same operation
    let run = |y: &Spy, at: &Path, k: &'static str, f: &mut dyn FnMut(&mut Purse) -> Result<(), Fail>| {
        *y.dead.lock().unwrap() = Some(k);
        assert!(f(&mut Purse::open(at, &cash).unwrap()).is_err(), "{k}");
        *y.dead.lock().unwrap() = None;
        let mut w = Purse::open(at, &cash).unwrap();
        if w.c.pending.is_some() { w.c.resume(y, &p).unwrap(); } else { f(&mut w).unwrap(); }
        w.save().unwrap();
        w
    };
    let w = run(&y, &at, "ROLL", &mut |w| w.c.reserve(&y, &p, cash.zone()).map(|_| ()));
    let r = w.c.resv[0].r;
    assert_eq!((w.c.b, w.c.resv.len()), (1000 - 255, 1)); // the collateral was locked once
    drop(w);
    let bill = { let mut b = Purse::open(&bt, &cash).unwrap(); let x = b.c.invoice_in(&p, cash.zone()).unwrap(); b.save().unwrap(); x };
    let slip = Arc::new(Mutex::new(None));
    drop(run(&y, &at, "SPEND", &mut |w| { let m = w.c.pay(&y, &p, 0, 0, &bill, 1, &[r], &mut || ())?; *slip.lock().unwrap() = Some(m); Ok(()) }));
    let slip = slip.lock().unwrap().take().unwrap();
    let leaf = { let mut b = Purse::open(&bt, &cash).unwrap(); b.c.accept(&y, &p, &slip).unwrap(); b.c.inbox[0].1 }; // acceptance is written before the network too: there is no `save` here
    y.at = bt.clone();
    let x = { let mut a = Purse::open(&at, &cash).unwrap(); let x = a.c.invoice(); a.save().unwrap(); x };
    drop(run(&y, &bt, "PASS", &mut |w| { w.c.hurry(leaf); w.c.pass(&y, &p, leaf, &x, 1, &[leaf], &mut || ()).map(|_| ()) }));
    y.at = at.clone();
    let mut w = run(&y, &at, "BURN", &mut |w| if w.c.close(&y, &p, 0, &[r]).is_empty() { Err(Fail(vec![])) } else { Ok(()) });
    let v = &w.c.resv[0];
    let done = zk::batch(&(0..zk::SLOTS).map(|i| if v.batch.unwrap()[i] { zk::nullifier(w.c.sk, v.r, i) } else { zk::dummy(w.c.sk, v.r, i) }).collect::<Vec<_>>());
    w.c.settle(&y, &p, 0, &[r], &[done]).unwrap();
    let seen = y.seen.lock().unwrap();
    for k in ["SPEND", "PASS", "ROLL", "BURN"] { assert!(seen.iter().any(|x| x == k), "{k}"); }
    // if the disk cannot be written nothing is sent and the state in memory does not change
    drop(seen);
    w.c.journal = Some(Arc::new(|_| false));
    let (n, before) = (y.seen.lock().unwrap().len(), w.c.commitment());
    assert!(w.c.reserve(&y, &p, cash.zone()).is_err() && w.c.pending.is_none());
    assert_eq!((y.seen.lock().unwrap().len(), w.c.commitment()), (n, before));
}

/// The same wallet cannot be open in two commands; a damaged file and another network are refused; the network file is checked.
#[test]
fn a_wallet_is_guarded() {
    let d = dir("guarded");
    let at = d.0.join("a");
    let acc = Purse::create(&at, 9).unwrap().unwrap();
    let (c, other) = (net(&d.0, 0, std::slice::from_ref(&acc)), net(&d.0, 0, std::slice::from_ref(&acc)));
    let w = Purse::open(&at, &c).unwrap();
    assert!(Purse::open(&at, &c).err().unwrap().contains("in another command"));
    w.save().unwrap();
    drop(w);
    assert!(Purse::open(&at, &other).err().unwrap().contains("belongs to another network"));
    use std::os::unix::fs::PermissionsExt;
    assert_eq!(std::fs::metadata(&at).unwrap().permissions().mode() & 0o777, 0o600);
    let t = std::fs::read_to_string(&at).unwrap();
    for i in [3, 20, t.len() / 2, t.len() - 3] { let mut x = t.clone().into_bytes(); x[i] = if x[i] == b'0' { b'1' } else { b'0' }; std::fs::write(&at, &x).unwrap(); assert!(Purse::open(&at, &c).is_err(), "{i}"); }
    std::fs::write(&at, &t[..t.len() - 9]).unwrap();
    assert!(Purse::open(&at, &c).is_err());
    std::fs::write(&at, &t).unwrap();
    Purse::open(&at, &c).unwrap();
    // a wallet whose account is not in the network file
    let bt = d.0.join("b");
    Purse::create(&bt, 9).unwrap();
    assert!(Purse::open(&bt, &c).err().unwrap().contains("account is not in the network file"));
    let k: Vec<_> = (0..4).map(|i| format!("{}@127.0.0.1:{}", card(&key(i)), i + 1)).collect();
    let text = |k: &[String], a: &[String]| Cash::text(1, 0, k, a);
    assert!(text(&k, std::slice::from_ref(&acc)).is_ok() && text(&k, &[acc.clone(), acc.clone()]).is_err() && text(&k, &["x=y".into()]).is_err());
    // the signing key, its proof and its owner are bound together
    let (c0, c1) = (card(&key(0)), card(&key(1)));
    assert_eq!(uncard(&c0).unwrap().0, hex(key(0).verifying_key().as_bytes()));
    assert_eq!(c0, card(&key(0)));
    let at = c0.find('+').unwrap() + 1;
    let swap = |x: String| { let mut k = k.clone(); k[0] = format!("{x}@127.0.0.1:1"); text(&k, &[]).err() };
    assert!(swap(c0.clone()).is_none());
    for x in [format!("{}{}", &c0[..at], &c1[at..]), c0[..at - 1].into(), format!("{c0}00"), format!("{}{}{}", &c0[..at], &c1[at..at + 64], &c0[at + 64..])] { assert!(swap(x).unwrap().contains("damaged relay identity")); }
    for i in [at + 5, at + 70, at + 150] { let mut x = c0.clone().into_bytes(); x[i] = if x[i] == b'1' { b'2' } else { b'1' }; assert!(swap(String::from_utf8(x).unwrap()).is_some(), "{i}"); }
    assert!(Cash::parse("zkp-cash-v1 1 3 0 1\n").err().unwrap().contains("old version"));
    std::fs::write(at_old(&d.0), "zkp-wallet-v1 - 00\n00\n").unwrap();
    assert!(Purse::read(&at_old(&d.0)).err().unwrap().contains("old version"));
}

/// The default way: the client connects only to the entry relay, and the entry gets none of this wallet's requests. Wallets with different entries pay each other.
#[test]
fn payments_touch_only_the_entry_relay() {
    let d = dir("entry");
    let a = d.0.join("a");
    let acc = Purse::create(&a, 1000).unwrap().unwrap();
    let c = net(&d.0, 4, &[acc]);
    let entry = |at: &Path| Hidden::new(&c.net, Purse::read(at).unwrap().1.sk).unwrap().entry;
    let ea = entry(&a);
    let b = (0..64).map(|i| d.0.join(format!("b{i}"))).find(|b| { Purse::create(b, 0).unwrap(); entry(b) != ea }).unwrap();
    let eb = entry(&b);
    // counting lines between client and relays; relays reach each other at the real address
    let hits: Arc<Vec<Mutex<usize>>> = Arc::new((0..4).map(|_| Mutex::new(0)).collect());
    let mut way = c.clone();
    way.net.at = c.net.at.iter().enumerate().map(|(i, to)| {
        let (l, to, hits) = (TcpListener::bind("127.0.0.1:0").unwrap(), to.clone(), hits.clone());
        let at = l.local_addr().unwrap().to_string();
        std::thread::spawn(move || for x in l.incoming().flatten() {
            *hits[i].lock().unwrap() += 1;
            let y = std::net::TcpStream::connect(&to).unwrap();
            for (mut p, mut q) in [(x.try_clone().unwrap(), y.try_clone().unwrap()), (y, x)] { std::thread::spawn(move || { let _ = std::io::copy(&mut p, &mut q); let _ = q.shutdown(std::net::Shutdown::Both); }); }
        });
        at
    }).collect();
    let only = |e: usize| { let h: Vec<usize> = hits.iter().map(|x| std::mem::take(&mut *x.lock().unwrap())).collect(); assert!((0..4).all(|i| (h[i] > 0) == (i == e)), "{e} {h:?}"); };
    hidden(&a, &way).lock(&way, 1).unwrap();
    only(ea);
    let bill = hidden(&b, &way).bill(&way).unwrap();
    only(eb);
    let slip = hidden(&a, &way).pay(&way, &bill, 20, true).unwrap();
    only(ea);
    assert!(!slip[0].get("cert").unwrap().split(',').any(|x| x.starts_with(&format!("{ea}="))));
    assert_eq!(hidden(&b, &way).take(&way, &slip).unwrap(), 20);
    assert_eq!(hidden(&b, &way).collect(&way).unwrap(), 16);
    only(eb);
    assert_eq!(hidden(&a, &way).free(&way).unwrap(), 223);
    assert_eq!(hidden(&a, &way).collect(&way).unwrap(), 12);
    only(ea);
    // the indicator is not empty: a wallet connecting directly touches all of them
    open(&a, &way);
    assert!(hits.iter().all(|x| *x.lock().unwrap() > 0));
}

/// With one relay down the way through the entry is not enough; the command does not connect directly by itself but names the option.
#[test]
fn a_payment_never_drops_the_entry_silently() {
    let d = dir("quiet");
    let a = d.0.join("a");
    let acc = Purse::create(&a, 1000).unwrap().unwrap();
    let c = net(&d.0, 3, std::slice::from_ref(&acc));
    std::fs::write(d.0.join("net"), Cash::text(1, zkproto::web::today(), &c.net.at.iter().enumerate().map(|(i, at)| format!("{}@{at}", card(&key(i)))).collect::<Vec<_>>(), &[acc]).unwrap()).unwrap();
    let show = |more: &[&str]| { let o = std::process::Command::new(env!("CARGO_BIN_EXE_zkp")).current_dir(&d.0).args([&["cash", "show", "net", "a"], more].concat()).output().unwrap(); (o.status.success(), String::from_utf8([o.stdout, o.stderr].concat()).unwrap()) };
    // while relays build the circuit keys they do not answer yet
    let end = std::time::Instant::now() + std::time::Duration::from_secs(90);
    while !show(&["--direct"]).0 { assert!(std::time::Instant::now() < end); std::thread::sleep(std::time::Duration::from_secs(1)); }
    let (ok, t) = show(&[]);
    assert!(!ok && t.contains("--direct"), "{t}");
    let (ok, t) = show(&["--direct"]);
    assert!(ok && t.contains("1000"), "{t}");
}

/// If there are relays outside the zone the entry is always one of them: the certificate has all approvals of the zone, so a missing signature does not reveal the entry.
#[test]
fn the_entry_is_outside_the_paying_zone() {
    let d = dir("out");
    let (a, b) = (d.0.join("a"), d.0.join("b"));
    let acc = Purse::create(&a, 1000).unwrap().unwrap();
    Purse::create(&b, 0).unwrap();
    let c = sized(&d.0, 6, 6, &[acc]);
    assert_eq!((c.zone(), c.entries()), (0b1111, 0b110000));
    let picks: std::collections::HashSet<_> = (1..20u64).map(|k| Hidden::among(&c.net, k.into(), c.entries()).unwrap().entry).collect();
    assert_eq!(picks, [4, 5].into());
    hidden(&a, &c).lock(&c, 1).unwrap();
    let bill = hidden(&b, &c).bill(&c).unwrap();
    let slip = hidden(&a, &c).pay(&c, &bill, 20, true).unwrap();
    assert_eq!(slip[0].get("cert").unwrap().split(',').map(|x| x.split('=').next().unwrap()).collect::<Vec<_>>(), ["0", "1", "2", "3"]);
    assert_eq!(hidden(&b, &c).take(&c, &slip).unwrap(), 20);
}

/// An amount that fits no single source is paid from several rights or received money; if interrupted it completes with the same parts.
#[test]
fn a_payment_can_be_joined_from_parts() {
    let d = dir("part");
    let (a, b, s) = (d.0.join("a"), d.0.join("b"), d.0.join("s"));
    let acc = Purse::create(&a, 1000).unwrap().unwrap();
    for x in [&b, &s] { Purse::create(x, 0).unwrap(); }
    let c = net(&d.0, 4, &[acc]);
    open(&a, &c).lock(&c, 1).unwrap();
    let mut slips = vec![];
    // 200 = 128 + 64 + 8; the last comes from the right worth 32, the rest is change
    for sum in [200, 5] {
        let bill = open(&b, &c).bill(&c).unwrap();
        slips.push((bill.clone(), open(&a, &c).pay(&c, &bill, sum, true).unwrap()));
    }
    let amounts = |v: &[Msg]| v.iter().map(|m| m.get("amount").unwrap().parse::<u64>().unwrap()).collect::<Vec<_>>();
    assert_eq!((amounts(&slips[0].1), amounts(&slips[1].1)), (vec![128, 64, 8], vec![5]));
    let mut w = open(&a, &c);
    assert!(w.pay(&c, &other(&slips[1].0), 2000, false).unwrap_err().contains("covers this amount"));
    assert_eq!(same(&w.pay(&c, &slips[0].0, 200, false).unwrap()), same(&slips[0].1));
    drop(w);
    // a certificate with one damaged part: the good ones are received but it is not reported complete; when the right one comes only the rest is added
    let mut w = open(&b, &c);
    let mut torn = slips[0].1.clone();
    torn[1] = torn[1].clone().with("amount", "65");
    assert!(w.take(&c, &torn).unwrap_err().contains("136 units were received; NOT ALL OF IT"));
    assert_eq!(w.take(&c, &slips[0].1).unwrap(), 64);
    assert!(w.take(&c, &slips[0].1).is_err() && w.take(&c, &[]).is_err());
    assert_eq!(w.take(&c, &slips[1].1).unwrap(), 5);
    drop(w);
    // of the four amounts received (128, 64, 8, 5) three are combined. While one must wait none is sent
    let bill = open(&s, &c).bill(&c).unwrap();
    let mut w = open(&b, &c);
    let first = w.c.inbox.iter().find(|x| x.0.a == 128).unwrap().1;
    w.c.hurry(first); // the first part could go; the others wait
    assert!(w.pay(&c, &bill, 199, false).unwrap_err().contains("--hurry"));
    assert!(w.c.bills.is_empty() && w.c.inbox.len() == 4 && w.c.passes.values().all(|x| x.event.is_none()));
    // if the signature of one part is missing none is sent
    let small = w.c.inbox.iter().find(|x| x.0.a == 8).unwrap().1;
    let kept = w.c.seals.remove(&fr(small)).unwrap();
    assert!(w.pay(&c, &bill, 199, true).unwrap_err().contains("have not signed"));
    assert!(w.c.bills.is_empty() && w.c.inbox.len() == 4);
    w.c.seals.insert(fr(small), kept);
    // the process dies after the first part: the record cannot write the second departure
    let disk = w.c.journal.take().unwrap();
    let n = Arc::new(Mutex::new(0));
    let k = n.clone();
    w.c.journal = Some(Arc::new(move |c| { let started = c.passes.values().filter(|x| x.event.is_some()).count(); *k.lock().unwrap() = started; started < 2 && disk(c) }));
    assert!(w.pay(&c, &bill, 199, true).unwrap_err().contains("could not be written to disk"));
    assert_eq!(*n.lock().unwrap(), 2);
    drop(w);
    let mut w = open(&b, &c);
    assert_eq!(w.c.bills[&bill].1.split(';').count(), 3);
    // money set aside by a half payment is not given to another: only 5 is left
    let other = open(&s, &c).bill(&c).unwrap();
    assert!(w.pay(&c, &other, 6, true).unwrap_err().contains("covers this amount"));
    for e in [w.collect(&c), w.free(&c)] { assert!(e.unwrap_err().contains(&bill)); }
    let v = w.pay(&c, &bill, 199, true).unwrap();
    assert_eq!(amounts(&v), [128, 64, 7]);
    assert_eq!(w.c.inbox.iter().map(|x| x.0.a).collect::<Vec<_>>(), [5, 1]);
    assert_eq!(open(&s, &c).take(&c, &v).unwrap(), 199);
    assert_eq!(w.collect(&c).unwrap(), 5 + 1 - 4); // once the half payment completes collection is free
}

/// A wallet with a password: every write is encrypted, a wrong password or a modified file does not open it, the password can be changed and removed.
#[test]
fn a_wallet_can_be_sealed_with_a_password() {
    let d = dir("password");
    let at = d.0.join("a");
    let acc = Purse::create_with(&at, 9, Some("right password")).unwrap().unwrap();
    let c = net(&d.0, 0, &[acc]);
    let read = || std::fs::read_to_string(&at).unwrap();
    let opens = |p: Option<&str>| Purse::open_with(&at, &c, p).map(|w| w.c.b);
    assert!(opens(None).unwrap_err().contains("a password is needed") && opens(Some("wrong")).unwrap_err().contains("wrong password"));
    assert!(Purse::create_with(&d.0.join("empty"), 9, Some("")).is_err() && !d.0.join("empty").exists());
    let w = Purse::open_with(&at, &c, Some("right password")).unwrap();
    // both `save` and the record before sending write encrypted; the nonce does not repeat
    let raw = hex(&w.c.bytes());
    let mut seen = std::collections::HashSet::new();
    for k in 0..4 {
        if k % 2 == 0 { w.save().unwrap() } else { assert!(w.c.journal.as_ref().unwrap()(&w.c)) }
        let t = read();
        assert!(t.starts_with("zkp-wallet-v4 ") && !raw.as_bytes().chunks(64).any(|x| x.len() == 64 && t.contains(std::str::from_utf8(x).unwrap())), "{k}");
        assert!(seen.insert(t.lines().nth(1).unwrap()[..48].to_string()));
    }
    drop(w);
    // header (network, salt), nonce, body, tag
    let t = read();
    let body = t.find('\n').unwrap() + 1;
    for i in [20, body - 5, body + 3, body + 60, t.len() - 3] {
        let mut x = t.clone().into_bytes();
        x[i] = if x[i] == b'0' { b'1' } else { b'0' };
        std::fs::write(&at, &x).unwrap();
        assert!(opens(Some("right password")).unwrap_err().contains("wrong password"), "{i}");
    }
    std::fs::write(&at, &t).unwrap();
    // commands: change, the old one does not open it, remove; a password for an unencrypted file is refused
    for (f, p) in [("p1", "right password\n"), ("p2", "new\n")] { std::fs::write(d.0.join(f), p).unwrap(); }
    let run = |a: &[&str]| { let o = std::process::Command::new(env!("CARGO_BIN_EXE_zkp")).current_dir(&d.0).args(a).output().unwrap(); (o.status.success(), String::from_utf8([o.stdout, o.stderr].concat()).unwrap()) };
    let salt = |t: &str| t.lines().next().unwrap().split(' ').nth(2).unwrap().to_string();
    assert!(!run(&["cash", "pass", "a", "--pass-file", "p2", "--new-pass-file", "p1"]).0 && read() == t);
    assert!(run(&["cash", "pass", "a", "--pass-file", "p1", "--new-pass-file", "p2"]).0 && salt(&read()) != salt(&t));
    assert!(opens(Some("right password")).is_err());
    assert_eq!(opens(Some("new")), Ok(9));
    assert!(run(&["cash", "pass", "a", "--pass-file", "p2", "--plain"]).0);
    assert!(opens(Some("new")).unwrap_err().contains("not encrypted"));
    assert_eq!(opens(None), Ok(9));
    assert!(run(&["cash", "wallet", "b", "--pass-file", "p1"]).0 && sealed(&d.0.join("b")).unwrap());
    assert!(run(&["cash", "wallet", "c", "--plain"]).0 && !sealed(&d.0.join("c")).unwrap());
}

/// A payment request of the same form but another one. The first byte may already be "00": writing "00" would then change nothing.
fn other(b: &str) -> String { format!("{}{}", if b.starts_with("00") { "01" } else { "00" }, &b[2..]) }

/// A receiver that dies after writing a certificate but before spreading it: the next command spreads it and gets the signature. A relay opens only with its own signing key.
#[test]
fn a_lost_receipt_is_sealed_later() {
    struct Nowhere;
    impl Net for Nowhere { fn call(&self, _: usize, _: &Msg) -> Option<Msg> { None } }
    let d = dir("late");
    let (a, b) = (d.0.join("a"), d.0.join("b"));
    let acc = Purse::create(&a, 1000).unwrap().unwrap();
    Purse::create(&b, 0).unwrap();
    let c = net(&d.0, 4, &[acc]);
    open(&a, &c).lock(&c, 1).unwrap();
    let bill = open(&b, &c).bill(&c).unwrap();
    let slip = open(&a, &c).pay(&c, &bill, 20, true).unwrap();
    { let mut w = Purse::open(&b, &c).unwrap(); assert_eq!(w.c.accept(&Nowhere, &c.net.p, &slip[0]).unwrap(), 20); w.save().unwrap(); }
    assert!(Purse::read(&b).unwrap().1.seals.is_empty());
    let mut w = Purse::open(&b, &c).unwrap();
    assert!(w.pay(&c, &other(&bill), 5, true).unwrap_err().contains("have not signed") && w.c.bills.is_empty());
    assert!(w.collect(&c).unwrap_err().contains("have not signed"));
    drop(w);
    assert_eq!(open(&b, &c).c.seals.len(), 1);
    assert_eq!(open(&b, &c).collect(&c).unwrap(), 16);
    // a relay whose key does not match the network file does not open
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let mut x = c.clone();
    x.net.p.keys.swap(0, 1);
    assert!(relay(x, key(0), &d.0.join("wrong"), l).unwrap_err().contains("signing key"));
}
