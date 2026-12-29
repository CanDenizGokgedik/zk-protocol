//! Does a relay slow down after minutes of load? The relay is a separate process; TCP (loopback) and disk are real.
//! Load: 16 connections keep sending different, valid certificates (one account step per eight payment certificates), so the log that cannot be deleted grows. A payment certificate
//! carries a split proof too. A week passes four times during the run: the relay advances its epoch and compacts its log while running. FINAL=1: certificates without proofs, no weeks pass. At the start
//! of each slice the same relay gets 32 `SPEND`s it has not seen: 16 under load, 16 with the load paused. SOAK=240 (default 60): seconds.
//! CONN=16: load connections. The load generator signs on the same cores and solves stamps when the relay is full: the rate is not the relay's limit, look at the CPU time.
//! FULL=1500: capacity instead of duration. This many payment certificates with stamps solved in advance arrive at once over 64 connections; with batch verification on and off, in turn.
//! BAD=0,1,5: for FULL, the percentage of certificates with an invalid split proof; each rate is measured separately.
//! LIST=1: the relay keeps shared lists too.
//! At the end the relay closes and reopens from the same file. Proofs are expensive, so the load itself is not `SPEND`.
use ark_bn254::{Bn254, Fr};
use ark_ff::UniformRand;
use ark_groth16::{Groth16, Proof};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ed25519_dalek::{Signer, SigningKey};
use std::{io::{BufRead, Read}, net::{SocketAddr, TcpListener, TcpStream}, path::Path, process::{Child, Command, Stdio}, sync::{atomic::{AtomicBool, AtomicU64, Ordering::SeqCst}, Arc, Mutex}, time::{Duration, Instant}};
use zkproto::{attest::{self, Ring, Seals}, client::*, gate, relay::*, wire::*, zk};

const PARTS: usize = 8;
fn keys() -> Vec<SigningKey> { (0..4u8).map(|i| SigningKey::from_bytes(&[i + 1; 32])).collect() }
fn params(genesis: std::collections::HashMap<String, String>) -> Params {
    let ring = Ring::new(keys().iter().map(|k| attest::Key::of(k).a).collect(), 2).unwrap();
    Params { n: 4, f: 1, q: 3, cap: 1 << zk::DEPTH, fee: 4, seals: Some(Arc::new(if std::env::var("LIST").is_ok() { Seals::new(ring) } else { Seals::only(ring) })), tokens: vec![], keys: keys().iter().map(|k| k.verifying_key()).collect(), genesis }
}
fn relay(a: &[String]) {
    let p = params(a[0].split(',').map(|x| x.split_once('=').unwrap()).map(|(k, v)| (k.to_string(), v.to_string())).collect());
    p.seals.as_ref().unwrap().verify(attest::Shape::Spend, &[], &[]);
    let t = Instant::now();
    let r = Arc::new(Mutex::new(Relay::open(0, keys()[0].clone(), p, Path::new(&a[1])).unwrap()));
    let (open, l) = (t.elapsed().as_secs_f64(), TcpListener::bind("127.0.0.1:0").unwrap());
    let (r2, gate) = (r.clone(), r.lock().unwrap().gate.clone());
    println!("{} {open}", l.local_addr().unwrap());
    std::thread::spawn(move || for s in l.incoming().flatten() { let r = r.clone(); std::thread::spawn(move || { while let Some(m) = read_msg(&s) { if write_msg(&s, &Relay::serve(&r, &m)).is_err() { break; } } }); });
    if std::env::var("SINGLE").is_ok() { gate.line.never(); }
    if let Ok(w) = std::env::var("WEEK").map(|x| x.parse::<f64>().unwrap()) { let r = r2; let mut e = 0; std::thread::spawn(move || loop {
        e += 1;
        std::thread::sleep(Duration::from_secs_f64(w));
        let t = Instant::now();
        r.lock().unwrap().advance(e);
        let (a, (old, new, stop)) = (t.elapsed(), Relay::tidy(&r).unwrap());
        eprintln!("       week {e}: epoch {:.0} ms; compaction {:.1} s, {:.0} -> {:.0} MB, writing paused {:.0} ms", a.as_secs_f64() * 1e3, t.elapsed().as_secs_f64(), old as f64 / 1048576., new as f64 / 1048576., stop.as_secs_f64() * 1e3);
    }); }
    let _ = std::io::stdin().read(&mut [0]);
    let (n, k) = *gate.line.made.lock().unwrap();
    if n > 0 { eprintln!("{n} batches, {:.1} proofs on average", k as f64 / n as f64); }
}
struct One(SocketAddr);
/// The load's connections stay open: a new connection per request would use up the ephemeral ports (~16 thousand) of a single machine in half a minute and cause false waits.
struct Keep(TcpStream);
impl Net for Keep { fn call(&self, _: usize, m: &Msg) -> Option<Msg> { write_msg(&self.0, m).ok()?; read_msg(&self.0) } }
impl Net for One { fn call(&self, _: usize, m: &Msg) -> Option<Msg> { let s = TcpStream::connect(self.0).ok()?; s.set_read_timeout(Some(Duration::from_secs(30))).ok()?; write_msg(&s, m).ok()?; read_msg(&s) } }
struct Mem(Vec<Mutex<Relay>>);
impl Net for Mem { fn call(&self, i: usize, m: &Msg) -> Option<Msg> { Some(Relay::serve(&self.0[i], m)) } }
fn start(all: &str, log: &Path, week: Option<f64>) -> (Child, One, f64) {
    let mut c = Command::new(std::env::current_exe().unwrap()).envs(week.map(|w| ("WEEK", w.to_string()))).args(["relay", all, log.to_str().unwrap()]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    let mut l = String::new();
    std::io::BufReader::new(c.stdout.take().unwrap()).read_line(&mut l).unwrap();
    let (at, open) = l.trim().split_once(' ').unwrap();
    (c, One(at.parse().unwrap()), open.parse().unwrap())
}
fn rss(pid: u32) -> f64 { String::from_utf8(Command::new("ps").args(["-o", "rss=", "-p", &pid.to_string()]).output().unwrap().stdout).unwrap().trim().parse::<f64>().unwrap() / 1024. }
/// CPU time used by the process (s)
fn cpu(pid: u32) -> f64 { String::from_utf8(Command::new("ps").args(["-o", "cputime=", "-p", &pid.to_string()]).output().unwrap().stdout).unwrap().trim().split([':', '-']).fold(0., |a, x| a * 60. + x.parse::<f64>().unwrap()) }
fn full(n: usize) {
    let sp = zk::Split { x: [3u64.into(), 4u64.into()], a: [5, 3], t: [6u64.into(), 7u64.into()], s: 8u64.into() };
    let (l, pf, ks) = (sp.public(), Proof::<Bn254>::deserialize_compressed(&zk::prove(zk::k_split(), sp)[..]).unwrap(), keys());
    let px = fr(zk::mix(zk::split(l[0], l[1]), l[2]));
    let make = |bad: bool| {
        let (x, mut o) = (fr(Fr::rand(&mut rand::rngs::OsRng)), vec![]);
        let mut p = Groth16::<Bn254>::rerandomize_proof(&zk::k_split().vk.vk, &pf, &mut rand::rngs::OsRng);
        if bad { p.c = p.a; } // valid points, a wrong proof: the error only shows in the pairing
        p.serialize_compressed(&mut o).unwrap();
        let c = cert(&(0..3).map(|j| (j, hex(&ks[j].sign(spend_stmt(&x, &px, 15).as_bytes()).to_bytes()))).collect::<Vec<_>>());
        gate::stamp(Msg::new("CERT x").with("kind", "PAID").with("l1", fr(l[0])).with("l2", fr(l[1])).with("vc", fr(l[2])).with("zone", "15").with("split", hex(&o)).with("nf", &x).with("cert", c), gate::WORK)
    };
    let rates: Vec<f64> = std::env::var("BAD").map_or(vec![0.; 3], |x| x.split(',').map(|x| x.parse().unwrap()).collect());
    for k in 0..2 * rates.len() {
        let bad = rates[k / 2] / 100.;
        let ms: Vec<Msg> = std::thread::scope(|s| { let h: Vec<_> = (0..8).map(|_| s.spawn(|| (0..n / 8).map(|_| make(rand::Rng::gen_bool(&mut rand::rngs::OsRng, bad))).collect::<Vec<_>>())).collect(); h.into_iter().flat_map(|h| h.join().unwrap()).collect() });
        let log = std::env::temp_dir().join(format!("zkp-soak-{}-{k}", std::process::id()));
        if k % 2 == 1 { std::env::set_var("SINGLE", "1") } else { std::env::remove_var("SINGLE") }
        let (mut child, one, _) = start("a=b", &log, None);
        assert_eq!(ask(&one, 0, &make(false)).unwrap().head, "200 OK"); // the circuit's key is built at the first certificate
        std::thread::sleep(Duration::from_millis(300));
        let (next, work, t) = (AtomicU64::new(0), cpu(child.id()), Instant::now());
        let mut v: Vec<f64> = std::thread::scope(|s| {
            let h: Vec<_> = (0..64).map(|_| s.spawn(|| { let (one, mut v) = (Keep(TcpStream::connect(one.0).unwrap()), vec![]); one.0.set_nodelay(true).unwrap();
                while let Some(m) = ms.get(next.fetch_add(1, SeqCst) as usize) { let t = Instant::now(); let h = one.call(0, m).unwrap().head; assert!(h == "200 OK" || bad > 0. && h == "403 BAD_SPLIT", "{h}"); v.push(t.elapsed().as_secs_f64() * 1e3); } v })).collect();
            h.into_iter().flat_map(|h| h.join().unwrap()).collect()
        });
        let t = t.elapsed().as_secs_f64();
        v.sort_by(f64::total_cmp);
        println!("%{:<4} bad, {}: {:.0} certificates/s; relay CPU {:.2} ms/certificate; wait median {:.0} ms, 99% {:.0} ms", bad * 100., if k % 2 == 1 { "singly" } else { "batched" }, v.len() as f64 / t, (cpu(child.id()) - work) * 1e3 / v.len() as f64, v[v.len() / 2], v[v.len() * 99 / 100]);
        drop(child.stdin.take());
        child.wait().unwrap();
        let _ = std::fs::remove_file(&log);
    }
}
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    if a.first().is_some_and(|x| x == "relay") { return relay(&a[1..]); }
    if let Ok(n) = std::env::var("FULL") { return full(n.parse().unwrap()); }
    let secs: u64 = std::env::var("SOAK").map_or(60, |x| x.parse().unwrap());
    let mut c: Vec<_> = (0..8).map(|_| Client::new(32)).collect();
    let p = params(c.iter().map(|c| (c.acct(), c.commitment())).collect());
    let net = Mem((0..4).map(|i| Mutex::new(Relay::new(i, keys()[i].clone(), p.clone()))).collect());
    let all = p.genesis.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(",");
    for c in &mut c { for _ in 0..4 { c.reserve(&net, &p, p.all()).unwrap(); } }
    let ms: Vec<_> = c.iter().flat_map(|c| (0..32).map(move |i| c.spend_msg(i / 8, i % 8, "event", &[]).unwrap().0)).collect();
    let mut left = ms.chunks(16);
    let log = std::env::temp_dir().join(format!("zkp-soak-{}", std::process::id()));
    let plain = std::env::var("FINAL").is_ok();
    let (mut child, one, _) = start(&all, &log, (!plain).then(|| secs as f64 / 4.5));
    // the split proof is not bound to the right that is spent (the certificate's signatures bind it). The relay remembers a verdict by the bytes of the proof: each certificate carries
    // a rerandomised form of a single proof that differs in every byte; it costs the same to verify and is cheaper to make than a new proof
    let sp = zk::Split { x: [3u64.into(), 4u64.into()], a: [5, 3], t: [6u64.into(), 7u64.into()], s: 8u64.into() };
    let (l, pf) = (sp.public(), Proof::<Bn254>::deserialize_compressed(&zk::prove(zk::k_split(), sp)[..]).unwrap());
    let paid = Msg::new("CERT x").with("kind", "PAID").with("l1", fr(l[0])).with("l2", fr(l[1])).with("vc", fr(l[2])).with("zone", "15");
    let fresh = || { let mut o = vec![]; Groth16::<Bn254>::rerandomize_proof(&zk::k_split().vk.vk, &pf, &mut rand::rngs::OsRng).serialize_compressed(&mut o).unwrap(); hex(&o) };
    let px = fr(zk::mix(zk::split(l[0], l[1]), l[2]));
    let (pid, peak) = (child.id(), Mutex::new(0f64));
    let (sent, stop, pause, ks, last) = (AtomicU64::new(0), AtomicBool::new(false), AtomicBool::new(false), keys(), Mutex::new(None));
    println!("{:>6}{:>12}{:>10}{:>9}{:>9}   {:<26}{:<26}", "s", "cert", "rate/s", "memory", "file", "SPEND loaded (med/max)", "SPEND idle");
    std::thread::scope(|s| {
        for _ in 0..std::env::var("CONN").map_or(16, |x| x.parse().unwrap()) { s.spawn(|| { let one = Keep(TcpStream::connect(one.0).unwrap()); one.0.set_nodelay(true).unwrap(); while !stop.load(SeqCst) {
            if pause.load(SeqCst) { std::thread::sleep(Duration::from_millis(1)); continue; }
            let (i, x, y) = (sent.load(SeqCst), Fr::rand(&mut rand::rngs::OsRng), Fr::rand(&mut rand::rngs::OsRng));
            let (x, y) = (fr(x), fr(y));
            let sign = |t: &str| cert(&(0..3).map(|j| (j, hex(&ks[j].sign(t.as_bytes()).to_bytes()))).collect::<Vec<_>>());
            let m = if i % 9 == 8 { Msg::new("CERT x").with("kind", "ROLL").with("acct", &x).with("seq", "1").with("new", &y).with("r", &y).with("sigma", &x).with("cert", sign(&step_stmt(&x, 1, &y, &y, &x))) }
                else if !plain { paid.clone().with("nf", &x).with("split", fresh()).with("cert", sign(&spend_stmt(&x, &px, 15))) }
                else { Msg::new("CERT x").with("kind", "FINAL").with("nf", &x).with("x", &y).with("zone", "15").with("cert", sign(&spend_stmt(&x, &y, 15))) };
            let r = ask(&one, 0, &m).unwrap();
            assert_eq!(r.head, "200 OK");
            sent.fetch_add(1, SeqCst);
            *last.lock().unwrap() = Some(m);
        } }); }
        s.spawn(|| while !stop.load(SeqCst) { let m = rss(pid); let mut p = peak.lock().unwrap(); *p = p.max(m); drop(p); std::thread::sleep(Duration::from_millis(100)); });
        let work = cpu(pid);
        let (t, mut before) = (Instant::now(), (0., 0));
        for k in 0..PARTS {
            std::thread::sleep((t + Duration::from_secs_f64((secs * k as u64) as f64 / (PARTS - 1) as f64)).saturating_duration_since(Instant::now()).max(Duration::from_millis(300)));
            let (now, n) = (t.elapsed().as_secs_f64(), sent.load(SeqCst));
            let mut burst = |quiet: bool| {
                pause.store(quiet, SeqCst);
                if quiet { std::thread::sleep(Duration::from_millis(300)); }
                let mut v: Vec<_> = left.next().unwrap().iter().map(|m| { let t = Instant::now(); let r = ask(&one, 0, m).unwrap(); assert_eq!(r.head, "200 ACK"); t.elapsed().as_secs_f64() * 1e3 }).collect();
                v.sort_by(f64::total_cmp);
                format!("{:.1} / {:.1} ms", v[8], v[15])
            };
            let (busy, calm) = (burst(false), burst(true));
            println!("{now:>6.0}{n:>12}{:>10.0}{:>6.0} MB{:>6.0} MB   {busy:<26}{calm:<26}", (n - before.1) as f64 / (now - before.0), rss(child.id()), std::fs::metadata(&log).unwrap().len() as f64 / 1048576.);
            before = (now, n);
            pause.store(false, SeqCst);
        }
        stop.store(true, SeqCst);
        println!("relay CPU {:.2} ms/certificate (compaction included)", (cpu(pid) - work) * 1e3 / sent.load(SeqCst) as f64);
    });
    let end = Instant::now();
    drop(child.stdin.take());
    child.wait().unwrap();
    println!("closed ({:.1} s); at most {:.0} MB while running", end.elapsed().as_secs_f64(), peak.lock().unwrap());
    let mut open = 0.;
    for name in ["first", "second"] {
        let (mut child, one, t) = start(&all, &log, None);
        println!("{name} opening {t:.1} s; memory {:.0} MB; file {:.0} MB", rss(child.id()), std::fs::metadata(&log).unwrap().len() as f64 / 1048576.);
        // the last certificate was not forgotten, no vote is given to another event
        let m = last.lock().unwrap().clone().unwrap();
        assert_eq!(ask(&one, 0, &m).unwrap().head, "200 OK");
        assert_eq!(ask(&one, 0, &ms[0]).unwrap().head, "200 ACK");
        open += t;
        drop(child.stdin.take());
        child.wait().unwrap();
    }
    assert!(open > 0.);
    for e in std::fs::read_dir(std::env::temp_dir()).unwrap().flatten() { if e.file_name().to_string_lossy().starts_with(&*log.file_name().unwrap().to_string_lossy()) { std::fs::remove_file(e.path()).unwrap(); } }
}
