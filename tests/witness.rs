//! A relay (payment or voting) started from an old backup or a log missing its end stays silent; nobody can silence a healthy relay.
use ed25519_dalek::{Signer, SigningKey};
use std::{net::TcpListener, path::{Path, PathBuf}, process::{Child, Command, Stdio}, sync::{Arc, Mutex}, time::{Duration, Instant}};
use zkproto::{attest::card, cash::*, chain, client::{cert, Client, Net}, relay::*, wire::*, witness::*};

struct Dir(PathBuf);
impl Drop for Dir { fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); } }
fn dir(n: &str) -> Dir { let d = std::env::temp_dir().join(format!("zkp-witness-{n}-{}", std::process::id())); let _ = std::fs::remove_dir_all(&d); std::fs::create_dir(&d).unwrap(); Dir(d) }
fn key(i: usize) -> SigningKey { SigningKey::from_bytes(&[i as u8 + 1; 32]) }
fn mark(net: &str, from: usize, count: u64, by: usize) -> Msg {
    Msg::new("MARK x").with("from", from.to_string()).with("count", count.to_string()).with("sig", hex(&key(by).sign(mark_stmt(net, from, count).as_bytes()).to_bytes()))
}
/// Four relays in separate processes
struct Procs<'a> { d: &'a Path, c: Cash, up: Vec<Option<Child>>, strict: bool, copies: bool }
impl Procs<'_> {
    fn new<'a>(d: &'a Path, accounts: &[String]) -> Procs<'a> {
        let at: Vec<_> = (0..4).map(|_| TcpListener::bind("127.0.0.1:0").unwrap()).collect::<Vec<_>>().iter().enumerate().map(|(i, l)| format!("{}@{}", card(&key(i)), l.local_addr().unwrap())).collect();
        let t = Cash::text(1, zkproto::web::today() - 7, &at, accounts).unwrap();
        std::fs::write(d.join("net"), &t).unwrap();
        for i in 0..4 { std::fs::write(d.join(format!("k{i}")), hex(&[i as u8 + 1; 32])).unwrap(); }
        Procs { d, c: Cash::parse(&t).unwrap(), up: (0..4).map(|_| None).collect(), strict: false, copies: false }
    }
    fn start(&mut self, i: usize) { self.up[i] = Some(Command::new(env!("CARGO_BIN_EXE_zkp")).current_dir(self.d).args(["cash", "relay", "net", &format!("k{i}"), &format!("log{i}")]).args(self.strict.then_some("--strict")).args(self.copies.then_some("--copies")).stdout(Stdio::null()).stderr(Stdio::null()).spawn().unwrap()); }
    fn stop(&mut self, i: usize) { if let Some(mut p) = self.up[i].take() { p.kill().unwrap(); p.wait().unwrap(); } }
    fn log(&self, i: usize) -> PathBuf { self.d.join(format!("log{i}")) }
    /// The relay's definite answer; waits while it asks the others at startup.
    fn say(&self, i: usize, m: &Msg) -> String {
        let t = Instant::now();
        loop {
            if let Some(a) = self.c.net.call(i, m) { if a.head != ASKING { return a.head; } }
            assert!(t.elapsed() < Duration::from_secs(60), "relay {i} does not answer");
            std::thread::sleep(Duration::from_millis(50));
        }
    }
    /// until the number of `i`'s last record is visible at the others
    fn witnessed(&self, i: usize, who: usize) {
        let (n, t) = (chain::read(&self.log(i)).unwrap().chain.n, Instant::now());
        while self.c.net.call(who, &mark(&self.c.net.id, i, 0, i)).unwrap().get("count").map_or(true, |c| c.parse::<u64>().unwrap() < n) { assert!(t.elapsed() < Duration::from_secs(20)); std::thread::sleep(Duration::from_millis(50)); }
    }
}
impl Drop for Procs<'_> { fn drop(&mut self) { for i in 0..4 { self.stop(i); } } }
fn open(at: &Path, c: &Cash) -> Purse { let mut p = Purse::open(at, c).unwrap(); p.direct = true; p.sync(c).unwrap(); p }

/// Relay 0 approves a right, then starts with a backup from before that approval. It is asked to approve another payment with the forgotten right.
#[test]
fn a_relay_restored_from_an_old_backup_falls_silent() {
    let d = dir("backup");
    let (a, b) = (d.0.join("a"), d.0.join("b"));
    let acc = Purse::create(&a, 1000).unwrap().unwrap();
    Purse::create(&b, 0).unwrap();
    let mut p = Procs::new(&d.0, &[acc]);
    for i in 0..4 { p.start(i); }
    for i in 0..4 { assert_eq!(p.say(i, &Msg::new("DESCRIBE x")), "200 OK"); }
    let c = p.c.clone();
    open(&a, &c).lock(&c, 1).unwrap();
    p.witnessed(0, 1);
    // the backup: log and side files together
    let files = ["log0", "log0.marks", "log0.tape"];
    let keep = |to: &str| for f in files { let _ = std::fs::copy(d.0.join(f), d.0.join(format!("{to}{f}"))); };
    let back = |from: &str| for f in files { let _ = std::fs::remove_file(d.0.join(f)); let _ = std::fs::copy(d.0.join(format!("{from}{f}")), d.0.join(f)); };
    p.stop(0);
    keep("old-");
    p.start(0);
    assert_eq!(p.say(0, &Msg::new("DESCRIBE x")), "200 OK"); // if nothing is missing the relay opens normally
    let bill = open(&b, &c).bill(&c).unwrap();
    let before = Purse::read(&a).unwrap().1; // a wallet from before the payment: tries to spend the same right elsewhere
    open(&a, &c).pay(&c, &bill, 1, true).unwrap();
    let used = Purse::read(&a).unwrap().1.resv[0].slots.iter().position(|s| s.used).unwrap();
    let twice = { let mut m: Client = before; m.seals = Purse::read(&a).unwrap().1.seals; assert!(m.spend_to(&c.net, &c.net.p, 0, used, "another", &[], &[], &mut || ()).is_err()); m.spend_msg(0, used, "another", &[]).unwrap().0 };
    assert_eq!(p.say(0, &twice), "409 STATE_FORKED");
    for j in 1..4 { p.witnessed(0, j); }
    p.stop(0);
    keep("new-");
    back("old-");
    p.start(0);
    assert_eq!(p.say(0, &twice), BEHIND);
    assert_eq!(p.say(0, &Msg::new("DESCRIBE x")), BEHIND);
    // a silent relay adds nothing to its log, so a restart does not rescue it; the network works with the other three
    let len = std::fs::metadata(p.log(0)).unwrap().len();
    let bill = open(&b, &c).bill(&c).unwrap();
    open(&a, &c).pay(&c, &bill, 2, true).unwrap();
    assert_eq!(std::fs::metadata(p.log(0)).unwrap().len(), len);
    p.stop(0);
    p.start(0);
    assert_eq!(p.say(0, &twice), BEHIND);
    // a deleted log is behind too
    p.stop(0);
    for f in files { let _ = std::fs::remove_file(d.0.join(f)); }
    p.start(0);
    assert_eq!(p.say(0, &twice), BEHIND);
    std::thread::sleep(Duration::from_millis(2500));
    assert_eq!(std::fs::metadata(p.log(0)).unwrap().len(), 0); // it does not write the week change either: if it did, its number would eventually catch up with the others
    // only the end of the log is missing: the relay's own side file is enough, even with the others down
    p.stop(0);
    back("new-");
    let whole = std::fs::read_to_string(p.log(0)).unwrap();
    let cut = whole[..whole.len() - 2].rfind("\n\n").unwrap() + 2;
    std::fs::write(p.log(0), &whole[..cut]).unwrap();
    for i in 1..4 { p.stop(i); }
    p.start(0);
    assert_eq!(p.say(0, &twice), BEHIND);
    // once the right log is back the relay returns and remembers its vote
    p.stop(0);
    back("new-");
    for i in 0..4 { p.start(i); }
    assert_eq!(p.say(0, &twice), "409 STATE_FORKED");
}

fn alone(d: &Path, c: &Cash) -> (Arc<Mutex<Relay>>, Arc<Witness>) {
    let r = Arc::new(Mutex::new(Relay::open(0, key(0), c.net.p.clone(), &d.join("log0")).unwrap()));
    (r.clone(), Witness::start(Arc::new(c.net.clone()), 0, key(0), r, &d.join("log0"), || 0).unwrap())
}

/// A relay that cannot reach the others does not vote; `n-1-f` answers are enough.
#[test]
fn a_relay_asks_before_it_votes() {
    let d = dir("ask");
    let mut p = Procs::new(&d.0, &[]);
    p.start(1);
    let (r, w) = alone(&d.0, &p.c);
    p.say(1, &Msg::new("MARK x").with("from", "0"));
    assert!(!w.wait(Duration::from_secs(3)));
    assert_eq!(Relay::serve(&r, &Msg::new("DESCRIBE x")).head, ASKING);
    assert_eq!(r.lock().unwrap().handle(&Msg::new("DESCRIBE x")).head, ASKING);
    p.start(2);
    assert!(w.wait(Duration::from_secs(60)));
    assert_eq!(Relay::serve(&r, &Msg::new("DESCRIBE x")).head, "200 OK");
    // evidence arriving later silences it too: a number signed by itself and larger than the running relay's
    let tip = r.lock().unwrap().tip();
    for m in [mark(&p.c.net.id, 0, tip + 5, 1), mark("another network", 0, tip + 5, 0), mark(&p.c.net.id, 1, tip + 5, 0), mark(&p.c.net.id, 0, tip + 5, 0).with("count", (tip + 6).to_string()), Msg::new("MARK x").with("from", "0").with("count", "999999"), mark(&p.c.net.id, 9, 5, 0), Msg::new("MARK x")] {
        let a = w.answer(&m);
        assert!(a.get("count").map_or(true, |c| c.parse::<u64>().unwrap() <= tip), "{}", a.encode());
        assert_eq!(Relay::serve(&r, &Msg::new("DESCRIBE x")).head, "200 OK");
    }
    assert_eq!(w.answer(&mark(&p.c.net.id, 0, tip + 5, 0)).get("count").unwrap(), (tip + 5).to_string());
    assert_eq!(Relay::serve(&r, &Msg::new("DESCRIBE x")).head, BEHIND);
    assert!(!w.wait(Duration::ZERO));
}

/// A relay knows the others' largest numbers after reopening too; a smaller one does not replace a larger one.
#[test]
fn marks_only_grow_and_survive_a_restart() {
    let d = dir("artar");
    let p = Procs::new(&d.0, &[]);
    let at = |w: &Witness| w.answer(&mark(&p.c.net.id, 2, 0, 2)).get("count").map(String::from).unwrap_or_default();
    let (_, w) = alone(&d.0, &p.c);
    assert_eq!(at(&w), "0"); // signed by the asker itself
    for n in [7, 90, 12] { w.answer(&mark(&p.c.net.id, 2, n, 2)); }
    assert_eq!(at(&w), "90");
    let t = Instant::now();
    while !std::fs::read_to_string(d.0.join("log0.marks")).unwrap_or_default().contains("2 90 ") { assert!(t.elapsed().as_secs() < 10); std::thread::sleep(Duration::from_millis(20)); }
    // a damaged side file line is skipped
    let f = std::fs::read_to_string(d.0.join("log0.marks")).unwrap();
    std::fs::write(d.0.join("log0.marks"), f + &format!("3 50 {}\nabc\n", "00".repeat(64))).unwrap();
    let (_, w) = alone(&d.0, &p.c);
    assert_eq!(at(&w), "90");
    assert!(w.answer(&mark(&p.c.net.id, 3, 0, 3)).get("count").unwrap() == "0");
}

/// The log's number does not decrease with compaction.
#[test]
fn compaction_keeps_the_record_number() {
    let d = dir("count");
    let c = Procs::new(&d.0, &[]).c.clone();
    let open = || Relay::open(0, key(0), c.net.p.clone(), &d.0.join("log0")).unwrap();
    let r = Mutex::new(open());
    let add = |r: &Mutex<Relay>, k: usize| for _ in 0..k {
        let (nf, x) = (fr(rnd()), fr(rnd()));
        let g = cert(&(0..3).map(|j| (j, hex(&key(j).sign(spend_stmt(&nf, &x, 15).as_bytes()).to_bytes()))).collect::<Vec<_>>());
        assert_eq!(Relay::serve(r, &Msg::new("CERT x").with("kind", "FINAL").with("nf", nf).with("x", x).with("zone", "15").with("cert", g)).head, "200 OK");
    };
    add(&r, 20);
    assert_eq!(r.lock().unwrap().tip(), 20);
    let (old, new, _) = Relay::tidy(&r).unwrap();
    assert!(new < old / 2);
    assert_eq!(r.lock().unwrap().tip(), 20);
    add(&r, 3);
    drop(r);
    for _ in 0..2 { assert_eq!(open().tip(), 23); } // the first one compacts at startup
    let r = Mutex::new(open());
    add(&r, 1);
    assert_eq!((r.lock().unwrap().tip(), chain::read(&d.0.join("log0")).unwrap().chain.n), (24, 24));
}
fn rnd() -> ark_bn254::Fr { ark_ff::UniformRand::rand(&mut rand::rngs::OsRng) }

/// A voting relay has two logs: the signatures it gave and its ballot box. If only the box comes from an old backup it is silent too and takes no part in counts.
#[test]
fn a_voting_relay_with_an_old_ballot_box_falls_silent() {
    use zkproto::{node::{Job, Network}, web::Card};
    const POLL: &str = "secret a\npublic b\nassert a * a == b\noutput y = a + 1\nmark me";
    let d = dir("box");
    let at: Vec<_> = (0..4).map(|_| TcpListener::bind("127.0.0.1:0").unwrap()).collect::<Vec<_>>().iter().enumerate().map(|(i, l)| format!("{}@{}", hex(key(i).verifying_key().as_bytes()), l.local_addr().unwrap())).collect();
    let t = Network::text(1, zkproto::web::today() - 7, &at, &[]).unwrap();
    std::fs::write(d.0.join("net"), &t).unwrap();
    let net = Network::parse(&t).unwrap();
    struct Up(Vec<Option<Child>>);
    impl Up { fn stop(&mut self, i: usize) { if let Some(mut p) = self.0[i].take() { p.kill().unwrap(); p.wait().unwrap(); } } }
    impl Drop for Up { fn drop(&mut self) { for i in 0..4 { self.stop(i); } } }
    let run = |i: usize| Command::new(env!("CARGO_BIN_EXE_zkp")).current_dir(&d.0).args(["relay", "net", &format!("k{i}"), &format!("log{i}"), "--copies"]).stdout(Stdio::null()).stderr(Stdio::null()).spawn().unwrap();
    for i in 0..4 { std::fs::write(d.0.join(format!("k{i}")), hex(&[i as u8 + 1; 32])).unwrap(); }
    let mut up = Up((0..4).map(|i| Some(run(i))).collect());
    let say = |i: usize, m: &Msg| { let t = Instant::now(); loop {
        if let Some(a) = net.call(i, m) { if a.head != ASKING { return a.head; } }
        assert!(t.elapsed() < Duration::from_secs(60), "relay {i} does not answer");
        std::thread::sleep(Duration::from_millis(50));
    } };
    let hello = Msg::new("HELLO x");
    for i in 0..4 { assert_eq!(say(i, &hello), "405 ONLY_RUN"); }
    Job::open(&net, &d.0.join("job"), POLL, "job", 2, &std::collections::HashMap::from([("b".into(), 49.into())]), None, None, None, None).unwrap();
    let (j, pk) = (Job::load(&net, &d.0.join("job")).unwrap(), std::fs::read(d.0.join("job/key.pk")).unwrap());
    let person = |sk: u64| Card { sk: sk.into(), facts: vec![("a".into(), 7)], list: None, typed: Default::default(), allow: Some(j.id.clone()), hits: None, turns: None };
    j.join(&net, &person(1), &pk, true).unwrap();
    let count = || chain::read(&d.0.join("log0")).unwrap().chain.n + chain::read(&d.0.join("log0.votes")).unwrap().chain.n;
    let settled = |more: u64| { let t = Instant::now(); while count() < more { assert!(t.elapsed().as_secs() < 20); std::thread::sleep(Duration::from_millis(50)); } };
    let told = |who: usize| { let t = Instant::now(); while net.call(who, &mark(&net.id, 0, 0, 0)).unwrap().get("count").map_or(true, |c| c.parse::<u64>().unwrap() < count()) { assert!(t.elapsed().as_secs() < 20); std::thread::sleep(Duration::from_millis(50)); } };
    settled(2);
    for i in 1..4 { told(i); }
    let put = |from: &str, to: &str| { std::fs::copy(d.0.join(from), d.0.join(to)).unwrap(); };
    up.stop(0);
    let before = count();
    put("log0.votes", "old");
    up.0[0] = Some(run(0));
    assert_eq!(say(0, &hello), "405 ONLY_RUN");
    j.join(&net, &person(2), &pk, true).unwrap();
    settled(before + 2);
    for i in 1..4 { told(i); }
    // only its owner learns the number: otherwise someone asking once a second would see when votes arrive
    for m in [Msg::new("MARK x").with("from", "0"), mark(&net.id, 0, 0, 1), mark("another network", 0, 0, 0)] { let a = net.call(1, &m).unwrap(); assert!(a.head == "403 NOT_YOURS" && a.get("count").is_err()); }
    up.stop(0);
    put("log0.votes", "new");
    put("old", "log0.votes");
    let _ = std::fs::remove_file(d.0.join("log0.marks"));
    up.0[0] = Some(run(0));
    for h in ["HELLO x".to_string(), format!("RESULTS zkp://net/{}", zkproto::run::id(&j.vk)), format!("STATE zkp://net/{}", zkproto::run::id(&j.vk)), "PREP zkp://net/x".into(), "OPEN zkp://net/x".into()] { assert_eq!(say(0, &Msg::new(&h).with("until", "0")), BEHIND, "{h}"); }
    j.join(&net, &person(3), &pk, true).unwrap(); // the other three are enough
    up.stop(0);
    put("new", "log0.votes");
    up.0[0] = Some(run(0));
    assert_eq!(say(0, &hello), "405 ONLY_RUN");
    // strict mode: the vote's signature is not given before the number is on the disks of two relays
    up.stop(0);
    j.join(&net, &person(4), &pk, true).unwrap();
    let (mine, theirs) = ["log0.votes", "log1.votes"].map(|f| chain::read(&d.0.join(f)).unwrap().text).into();
    let v: Vec<_> = theirs.lines().find(|l| l.starts_with("V ") && !mine.contains(l.split(' ').nth(4).unwrap().split(';').next().unwrap())).unwrap().split(' ').collect();
    let i: Vec<_> = v[4].split(';').collect();
    let vote = Msg::new(&format!("RUN zkp://net/{}", v[2])).with("until", v[1]).with("nul", i[0]).with("data", i[1]).with("proof", i[2]).with("vk", hex(&j.vk));
    up.0[0] = Some(Command::new(env!("CARGO_BIN_EXE_zkp")).current_dir(&d.0).args(["relay", "net", "k0", "log0", "--strict"]).stdout(Stdio::null()).stderr(Stdio::null()).spawn().unwrap());
    assert_eq!(say(0, &hello), "405 ONLY_RUN");
    for i in [2, 3] { up.stop(i); }
    assert_eq!(say(0, &vote), UNSEEN);
    up.0[2] = Some(run(2));
    let t = Instant::now();
    while say(0, &vote) != "200 ACK" { assert!(t.elapsed().as_secs() < 30); }
    // a relay with both logs deleted stays silent and does not start a new log
    up.stop(0);
    let had = count();
    for x in ["log0", "log0.votes", "log0.marks"] { std::fs::remove_file(d.0.join(x)).unwrap(); }
    up.0[0] = Some(run(0));
    assert_eq!(say(0, &hello), BEHIND);
    std::thread::sleep(Duration::from_millis(2500));
    assert_eq!(count(), 0);
    // both files come back from the copies at the others; the silent relay's empty log has not replaced the copies
    up.stop(0);
    for x in ["log0", "log0.votes"] { std::fs::remove_file(d.0.join(x)).unwrap(); }
    let o = Command::new(env!("CARGO_BIN_EXE_zkp")).current_dir(&d.0).args(["restore", "net", "k0", "log0"]).output().unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    assert!(count() >= had);
    up.0[0] = Some(run(0));
    assert_eq!((say(0, &hello), say(0, &vote)), ("405 ONLY_RUN".into(), "200 ACK".into()));
}

fn paid() -> Msg {
    let (nf, x) = (fr(rnd()), fr(rnd()));
    let g = cert(&(0..3).map(|j| (j, hex(&key(j).sign(spend_stmt(&nf, &x, 15).as_bytes()).to_bytes()))).collect::<Vec<_>>());
    Msg::new("CERT x").with("kind", "FINAL").with("nf", nf).with("x", x).with("zone", "15").with("cert", g)
}
/// Strict mode: the moment the answer is given the number is on the disks of at least two others. Even if the relay dies then and returns with an old backup, it stays silent.
#[test]
fn a_strict_relay_leaves_no_gap() {
    let d = dir("strict");
    let mut p = Procs::new(&d.0, &[]);
    p.strict = true;
    for i in 0..4 { p.start(i); }
    for i in 0..4 { p.say(i, &Msg::new("DESCRIBE x")); }
    assert_eq!(p.say(0, &paid()), "200 OK");
    p.stop(0);
    std::fs::copy(p.log(0), d.0.join("old")).unwrap();
    p.start(0);
    p.say(0, &Msg::new("DESCRIBE x"));
    std::thread::sleep(Duration::from_millis(1500)); // let the regular number round finish so the next one cannot use it
    assert_eq!(p.say(0, &paid()), "200 OK");
    for i in 0..4 { p.stop(i); } // all die at once
    let n = chain::read(&p.log(0)).unwrap().chain.n;
    let on = |i: usize| std::fs::read_to_string(d.0.join(format!("log{i}.marks"))).unwrap().lines().any(|l| l.starts_with(&format!("0 {n} ")));
    assert!((1..4).filter(|i| on(*i)).count() >= 2);
    std::fs::copy(d.0.join("old"), p.log(0)).unwrap();
    std::fs::remove_file(d.0.join("log0.marks")).unwrap();
    for i in 0..4 { p.start(i); }
    assert_eq!(p.say(0, &Msg::new("DESCRIBE x")), BEHIND);
    // without two relays to write the number to disk there is no answer; once the second is back the same request is approved. The connection lost with the one that closed is renewed
    let m = paid();
    for i in 1..4 { p.say(i, &Msg::new("DESCRIBE x")); }
    p.stop(0);
    p.stop(3);
    assert_eq!(p.say(1, &m), UNSEEN);
    p.start(3);
    let t = Instant::now();
    while p.say(1, &m) != "200 OK" { assert!(t.elapsed().as_secs() < 30); }
}

/// The number file does not grow and always holds the largest number.
#[test]
fn the_marks_file_stays_small() {
    let d = dir("small");
    let p = Procs::new(&d.0, &[]);
    let (_, w) = alone(&d.0, &p.c);
    let f = d.0.join("log0.marks");
    let mut most = 0;
    for n in 1..=1000 {
        let a = w.answer(&mark(&p.c.net.id, 2, n, 2).with("keep", "1"));
        assert!(a.get("kept").is_ok());
        let t = std::fs::read_to_string(&f).unwrap();
        assert!(t.lines().any(|l| l.starts_with(&format!("2 {n} "))));
        most = most.max(t.len());
    }
    assert!(most > 32 << 10 && most <= 64 << 10, "{most}");
    // a relay that cannot write does not claim to have stored it
    std::fs::remove_dir_all(&d.0).unwrap();
    let n = (1001..2000).find(|n| w.answer(&mark(&p.c.net.id, 2, *n, 2).with("keep", "1")).get("kept").is_err()).unwrap();
    assert!(w.answer(&mark(&p.c.net.id, 2, n, 2).with("keep", "1")).get("kept").is_err()); // nor on a repeat
    std::fs::create_dir(&d.0).unwrap();
    assert!(w.answer(&mark(&p.c.net.id, 2, n, 2).with("keep", "1")).get("kept").is_ok()); // once the disk recovers it stores it
    assert!(std::fs::read_to_string(&f).unwrap().contains(&format!("2 {n} ")));
}

/// A relay that lost its log returns from the encrypted copy at the others; it cannot return with a damaged, old or someone else's copy.
#[test]
fn a_lost_log_comes_back_from_the_copies() {
    let d = dir("copy");
    let mut p = Procs::new(&d.0, &[]);
    (p.strict, p.copies) = (true, true);
    for i in 0..4 { p.start(i); }
    for i in 0..4 { p.say(i, &Msg::new("DESCRIBE x")); }
    let copy = |j: usize| d.0.join(format!("log{j}.copy0.0"));
    let restore = || { let o = Command::new(env!("CARGO_BIN_EXE_zkp")).current_dir(&d.0).args(["restore", "net", "k0", "log0"]).output().unwrap(); (o.status.success(), String::from_utf8([o.stdout, o.stderr].concat()).unwrap()) };
    let lose = || for f in ["log0", "log0.marks", "log0.tape"] { let _ = std::fs::remove_file(d.0.join(f)); };
    let n = || chain::read(&p_log(&d.0)).unwrap().chain.n;
    fn p_log(d: &Path) -> PathBuf { d.join("log0") }
    let pay = |p: &Procs, k: usize| { let ms: Vec<_> = (0..k).map(|_| paid()).collect(); for m in &ms { assert_eq!(p.say(0, m), "200 OK"); } ms };
    let first = pay(&p, 100); // too much for one message
    std::thread::sleep(Duration::from_millis(2500)); // let the copies of all four relays catch up
    // there is no plain text in the copy
    let raw = std::fs::read(copy(1)).unwrap();
    let nf = first[0].get("nf").unwrap().as_bytes();
    assert!(raw.len() > 40_000 && !raw.windows(16).any(|w| w == &nf[..16]) && !raw.windows(4).any(|w| w == b"CERT"));
    let old: Vec<_> = (1..4).map(|j| std::fs::read(copy(j)).unwrap()).collect();
    // the moment the answer is given all relays die and the log is lost
    pay(&p, 5);
    for i in 0..4 { p.stop(i); }
    let (whole, had) = (std::fs::read(p.log(0)).unwrap(), n());
    lose();
    for i in 1..4 { p.start(i); }
    for i in 1..4 { p.say(i, &Msg::new("DESCRIBE x")); }
    let (ok, t) = restore();
    assert!(ok, "{t}");
    assert_eq!((std::fs::read(p.log(0)).unwrap() == whole, n()), (true, had));
    let (ok, t) = restore();
    assert!(!ok && t.contains("is not overwritten"), "{t}");
    p.start(0);
    assert_eq!(p.say(0, &Msg::new("DESCRIBE x")), "200 OK");
    pay(&p, 1);
    std::thread::sleep(Duration::from_millis(2500)); // let all three copies catch up
    p.stop(0);
    let had = n();
    let good: Vec<_> = (1..4).map(|j| std::fs::read(copy(j)).unwrap()).collect();
    lose();
    // one damaged, one incomplete: the good one is chosen whichever relay has it
    let j = 0;
    for at in 0..3 {
        lose();
        for k in 0..3 { let mut b = good[j].clone(); if k == (at + 1) % 3 { b[5000] ^= 1; } else if k != at { let l = b.len() - 1; b.truncate(l); } std::fs::write(copy(k + 1), b).unwrap(); }
        assert!(restore().0);
        assert_eq!(n(), had);
    }
    // all damaged: no return, and no file is written
    lose();
    for k in 1..4 { let mut b = good[j].clone(); b[5000] ^= 1; std::fs::write(copy(k), b).unwrap(); }
    let (ok, t) = restore();
    assert!(!ok && t.contains("was altered") && !p.log(0).exists(), "{t}");
    assert!(std::fs::read_dir(&d.0).unwrap().all(|f| { let f = f.unwrap().file_name().into_string().unwrap(); !f.contains("resync") && !f.contains("live") }));
    // a valid but old copy: it is restored, and the relay is silent once it starts
    for k in 1..4 { std::fs::write(copy(k), &old[k - 1]).unwrap(); }
    assert!(restore().0);
    assert!(n() < had);
    p.start(0);
    assert_eq!(p.say(0, &Msg::new("DESCRIBE x")), BEHIND);
    std::thread::sleep(Duration::from_millis(1500));
    for k in 1..4 { assert_eq!(std::fs::read(copy(k)).unwrap(), old[k - 1]); } // a log that is behind is not copied
    // log and copies are given only to relays of the network, a copy only to its owner
    let ask = |verb: &str, from: usize, to: usize, by: usize| Msg::new(&format!("{verb} x")).with("from", from.to_string()).with("file", "0").with("at", "0").with("gen", "-")
        .with("sig", hex(&key(by).sign(format!("zkp-v0|{verb}|{}|{from}|{to}|0|0", p.c.net.id).as_bytes()).to_bytes()));
    let head = |to: usize, m: &Msg| p.c.net.call(to, m).unwrap().head;
    for v in ["LOG", "COPY"] { for m in [ask(v, 0, 2, 9), ask(v, 0, 1, 1), ask(v, 0, 3, 0), ask(v, 9, 1, 9)] { assert_eq!(head(1, &m), "403 NOT_A_RELAY"); } }
    assert_eq!((head(1, &ask("LOG", 2, 1, 2)), head(1, &ask("COPY", 0, 1, 0))), ("200 OK".into(), "200 OK".into()));
    assert_eq!(head(0, &ask("LOG", 2, 0, 2)), ASKING);
}

/// Compaction writes a new file: it is not appended to the old copy but sent from the start, even if the new file is longer than the old one.
#[test]
fn a_rewritten_log_is_copied_from_the_start() {
    use zkproto::copy::Owner;
    let d = dir("fresh");
    let p = Procs::new(&d.0, &[]);
    let (net, f) = (&p.c.net, d.0.join("log0"));
    let o = Owner::new(&net.id, &key(0), vec![f.clone()]);
    let ask = |at: usize, gen: &str| o.answer(net, 0, &Msg::new("LOG x").with("from", "1").with("file", "0").with("at", at.to_string()).with("gen", gen).with("sig", hex(&key(1).sign(format!("zkp-v0|LOG|{}|1|0|0|{at}", net.id).as_bytes()).to_bytes())), 7).unwrap();
    std::fs::write(&f, "a".repeat(100)).unwrap();
    let a = ask(0, "-");
    let g = a.get("gen").unwrap().to_string();
    assert!(a.get("data").is_ok() && a.get("more").is_err());
    let a = ask(60, &g);
    assert_eq!((a.get("at").unwrap(), a.get("data").unwrap().len()), ("60", 2 * (24 + 40 + 16)));
    assert!(ask(100, &g).get("data").is_err()); // nothing new
    std::fs::write(d.0.join("new"), "b".repeat(200)).unwrap();
    std::fs::rename(d.0.join("new"), &f).unwrap();
    let a = ask(100, &g);
    assert!(a.get("at").unwrap() == "0" && a.get("gen").unwrap() != g);
}

/// A long existing log is fetched with pieces requested in a row; once complete it is not fetched again, and the file that comes back is the same.
#[test]
fn a_long_log_is_copied_once() {
    let d = dir("long");
    let mut p = Procs::new(&d.0, &[]);
    p.copies = true;
    let r = Mutex::new(Relay::open(0, key(0), p.c.net.p.clone(), &p.log(0)).unwrap());
    for _ in 0..1500 { assert_eq!(Relay::serve(&r, &paid()).head, "200 OK"); }
    drop(r);
    for i in 0..4 { p.start(i); }
    let copy = |j: usize| d.0.join(format!("log{j}.copy0.0"));
    let t = Instant::now();
    while (1..4).any(|j| !copy(j).exists()) { assert!(t.elapsed().as_secs() < 60); std::thread::sleep(Duration::from_millis(50)); }
    let log = std::fs::read(p.log(0)).unwrap();
    assert!(log.len() > 3 * (28 << 10), "{}", log.len());
    let ino = |j: usize| std::os::unix::fs::MetadataExt::ino(&std::fs::metadata(copy(j)).unwrap());
    let was = [ino(1), ino(2), ino(3)];
    for _ in 0..60 { std::thread::sleep(Duration::from_millis(50)); assert!((1..4).all(|j| !d.0.join(format!("log{j}.copy0.0.new")).exists())); }
    assert_eq!([ino(1), ino(2), ino(3)], was);
    let to = d.0.join("resync");
    zkproto::copy::restore(&p.c.net, &key(0), std::slice::from_ref(&to)).unwrap();
    assert!(std::fs::read(&to).unwrap() == log);
}

/// A compacted log is copied before it takes over: after the switch only what was added is requested, and the number never waits.
#[test]
fn a_shortened_log_is_copied_before_the_swap() {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
    use zkproto::{copy::{give, restore, Copies, Owner}, link::Link};
    let d = dir("once");
    let c = Procs::new(&d.0, &[]).c.clone();
    let net = Arc::new(c.net.clone());
    let log = |i: usize| d.0.join(format!("log{i}"));
    let r = Arc::new(Mutex::new(Relay::open(0, key(0), net.p.clone(), &log(0)).unwrap()));
    let own = Arc::new(Owner::new(&net.id, &key(0), vec![log(0)]));
    let (swapped, again) = (Arc::new(AtomicBool::new(false)), Arc::new(AtomicUsize::new(0)));
    for i in 0..3 {
        let l = TcpListener::bind(&net.at[i]).unwrap();
        let (net, r, own, swapped, again, log) = (net.clone(), r.clone(), own.clone(), swapped.clone(), again.clone(), log(i));
        std::thread::spawn(move || for s in l.incoming().flatten() {
            let (net, r, own, swapped, again, log) = (net.clone(), r.clone(), own.clone(), swapped.clone(), again.clone(), log.clone());
            std::thread::spawn(move || {
                let Ok(mut l) = Link::accept(Box::new(s), &net.id, &key(i)) else { return };
                while let Ok(m) = l.hear() {
                    let a = if i > 0 { give(&net, i, &log, &m) } else { let n = r.lock().unwrap().tip(); own.answer(&net, 0, &m, n) }.unwrap_or_else(|e| Msg::new(&e));
                    // asking for a second piece after the switch means fetching the file from the start
                    if i == 0 && swapped.load(SeqCst) && a.get("at") == Ok("28672") && a.get("data").is_ok() && m.get("next").is_err() { again.fetch_add(1, SeqCst); }
                    if l.say(&a).is_err() { return; }
                }
            });
        });
    }
    let add = |k: usize| { for _ in 0..k { assert_eq!(Relay::serve(&r, &paid()).head, "200 OK"); } r.lock().unwrap().tip() };
    let n = add(1500);
    let cs: Vec<_> = [1, 2].map(|i| Copies::start(net.clone(), i, key(i), &log(i), 1)).into();
    for c in &cs { assert!(c.until(0, n, Duration::from_secs(60))); }
    let was = std::fs::metadata(log(0)).unwrap().len();
    let mut during = 0;
    Relay::tidy_with(&r, |p| {
        during = add(5); // written while the preparation runs
        own.prepare(0, p, Duration::from_secs(60));
        for i in [1, 2] { assert!(d.0.join(format!("log{i}.copy0.0.soon")).exists()); }
        for c in &cs { assert!(c.until(0, during, Duration::from_secs(10))); } // the old copy advances meanwhile too
        swapped.store(true, SeqCst);
    }).unwrap();
    let now = std::fs::metadata(log(0)).unwrap().len();
    assert!(now < was / 2 && now > 3 * 28672, "{was} {now}");
    let n = add(5);
    for c in &cs { assert!(c.until(0, n, Duration::from_secs(10))); }
    assert_eq!(again.load(SeqCst), 0);
    let to = d.0.join("resync");
    assert_eq!(restore(&net, &key(0), std::slice::from_ref(&to)).unwrap()[0].1, n);
    assert!(std::fs::read(&to).unwrap() == std::fs::read(log(0)).unwrap());
    // with no copy holders left there is no wait, and one that does not answer cannot stall forever
    let alone = Owner::new(&net.id, &key(0), vec![log(0)]);
    let t = Instant::now();
    alone.prepare(0, &log(0), Duration::from_secs(60));
    assert!(t.elapsed() < Duration::from_secs(1));
    alone.answer(&net, 0, &Msg::new("LOG x").with("from", "1").with("file", "0").with("at", "0").with("gen", "-").with("sig", hex(&key(1).sign(format!("zkp-v0|LOG|{}|1|0|0|0", net.id).as_bytes()).to_bytes())), 0).unwrap();
    alone.prepare(0, &log(0), Duration::from_secs(2));
    assert!((2..5).contains(&t.elapsed().as_secs()));
}

/// While the replacement file is fetched, the live log is revisited regularly: at most one round of pieces in a row is requested.
#[test]
fn the_early_copy_takes_turns_with_the_live_log() {
    use zkproto::{copy::{Copies, Owner}, link::Link};
    let d = dir("order");
    let c = Procs::new(&d.0, &[]).c.clone();
    let net = Arc::new(c.net.clone());
    let (log, next) = (d.0.join("log0"), d.0.join("new"));
    std::fs::write(&log, [1; 100]).unwrap();
    std::fs::write(&next, vec![2; 40 * 28672]).unwrap();
    let own = Arc::new(Owner::new(&net.id, &key(0), vec![log]));
    let l = TcpListener::bind(&net.at[0]).unwrap();
    let run = Arc::new(Mutex::new((0, 0, 0))); // current run, longest, total
    let (n2, o2, r2) = (net.clone(), own.clone(), run.clone());
    std::thread::spawn(move || for s in l.incoming().flatten() {
        let (net, own, run) = (n2.clone(), o2.clone(), r2.clone());
        std::thread::spawn(move || {
            let Ok(mut l) = Link::accept(Box::new(s), &net.id, &key(0)) else { return };
            while let Ok(m) = l.hear() {
                { let mut r = run.lock().unwrap(); if m.get("next").is_ok() { r.0 += 1; r.2 += 1; } else { r.0 = 0; } r.1 = r.1.max(r.0); }
                if l.say(&own.answer(&net, 0, &m, 1).unwrap_or_else(|e| Msg::new(&e))).is_err() { return; }
            }
        });
    });
    let cs = Copies::start(net.clone(), 1, key(1), &d.0.join("log1"), 1);
    assert!(cs.until(0, 1, Duration::from_secs(20)));
    let t = Instant::now();
    own.prepare(0, &next, Duration::from_secs(60));
    assert!(t.elapsed() < Duration::from_secs(50));
    let r = *run.lock().unwrap();
    assert!(r.2 >= 40 && r.1 <= 13, "{r:?}");
}

/// Records sent with the number are not requested separately; a piece with a bad signature does not enter the copy; still it asks once a second (that is how compaction is learned).
#[test]
fn records_travel_with_the_number() {
    use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
    use zkproto::{chain::Book, copy::{give, restore, Copies, Owner}, link::Link};
    let d = dir("together");
    let c = Procs::new(&d.0, &[]).c.clone();
    let net = Arc::new(c.net.clone());
    let log = d.0.join("log0");
    let (mut b, _) = Book::open(&log).unwrap();
    b.add("first\n").unwrap();
    let own = Arc::new(Owner::new(&net.id, &key(0), vec![log.clone()]));
    let (asked, last) = (Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(1)));
    for i in 0..2 {
        let l = TcpListener::bind(&net.at[i]).unwrap();
        let (net, own, asked, last, mine) = (net.clone(), own.clone(), asked.clone(), last.clone(), d.0.join("log1"));
        std::thread::spawn(move || for s in l.incoming().flatten() {
            let (net, own, asked, last, mine) = (net.clone(), own.clone(), asked.clone(), last.clone(), mine.clone());
            std::thread::spawn(move || {
                let Ok(mut l) = Link::accept(Box::new(s), &net.id, &key(i)) else { return };
                while let Ok(m) = l.hear() {
                    if i == 0 { asked.fetch_add(1, SeqCst); }
                    let a = if i == 1 { give(&net, 1, &mine, &m) } else { let n = last.load(SeqCst) as u64; own.answer(&net, 0, &m, n) }.unwrap_or_else(|e| Msg::new(&e));
                    if l.say(&a).is_err() { return; }
                }
            });
        });
    }
    let cs = Copies::of(net.clone(), 1, key(1), &d.0.join("log1"), 1, &[0]);
    assert!(cs.until(0, 1, Duration::from_secs(20)));
    let mut add = |k: usize| { b.add(&format!("log {k}\n")).unwrap(); last.store(b.count() as usize, SeqCst); b.count() };
    let (t, was, mut n) = (Instant::now(), asked.load(SeqCst), 0);
    while t.elapsed() < Duration::from_millis(3500) {
        let c = add(n);
        let m = own.push(&net.id, 1, c, Msg::new("MARK x").with("count", c.to_string()));
        assert!(m.get("data").is_ok(), "{n}");
        cs.take(&net, 1, 0, &m);
        assert!(cs.until(0, c, Duration::from_secs(10)));
        n += 1;
    }
    let logs = asked.load(SeqCst) - was;
    assert!(logs >= 2 && logs < n / 2, "{logs} requests, {n} records");
    // altered data for the same place, or someone else's signature: dropped, and the right one is fetched with LOG
    for k in 0..2 {
        let c = add(1000 + k);
        let m = own.push(&net.id, 1, c, Msg::new("MARK x").with("count", c.to_string()));
        let get = |x: &str| m.get(x).unwrap().to_string();
        let data = if k == 0 { get("data").chars().rev().collect() } else { get("data") };
        let sig = if k == 0 { get("psig") } else { hex(&key(2).sign(b"x").to_bytes()) };
        cs.take(&net, 1, 0, &Msg::new("MARK x").with("gen", get("gen")).with("at", get("at")).with("count", c.to_string()).with("data", data).with("psig", sig));
        assert!(cs.until(0, c, Duration::from_secs(10)));
    }
    let to = d.0.join("resync");
    restore(&net, &key(0), std::slice::from_ref(&to)).unwrap();
    assert!(std::fs::read(&to).unwrap() == std::fs::read(&log).unwrap());
}
