//! How many SPENDs per second can a relay take, and what happens to latency under load? The relay is a separate process; TCP (loopback) and disk are real.
//! The clients run on the same machine and use the same cores: the number found is close to a lower bound compared with clients on another machine. There is no network delay.
//! LIST=1: the old path with a shared list (two proofs); the default is the single proof that verifies the signature inside.
//! SLOTS=8: verifications let through the gate at once (default: half the cores). ONLY=64: only this many clients in the closed loop. A run takes ~4-5 min, mostly preparing proofs.
//! The relay is new in each round: a repeated request would be answered from the cache and make the measurement look better than it is.
use ed25519_dalek::SigningKey;
use std::{io::{BufRead, Read}, net::{SocketAddr, TcpListener, TcpStream}, path::PathBuf, process::{Command, Stdio}, sync::{atomic::{AtomicUsize, Ordering::SeqCst}, Arc, Mutex}, time::{Duration, Instant}};
use zkproto::{attest::{self, Ring, Seals}, client::*, relay::*, wire::*, zk};

/// An account can open only a few reservations in a short time (`429 WAIT`); hence several accounts.
const WHO: usize = 8;
const RESV: usize = 4;
const MSGS: usize = WHO * RESV * 8;
const ROUNDS: usize = 6;
fn keys() -> Vec<SigningKey> { (0..4u8).map(|i| SigningKey::from_bytes(&[i + 1; 32])).collect() }
fn params(genesis: std::collections::HashMap<String, String>) -> Params { Params { n: 4, f: 1, q: 3, cap: 1 << zk::DEPTH, fee: 4, seals: std::env::var("LIST").is_err().then(|| Arc::new(Seals::only(Ring::new(keys().iter().map(|k| attest::Key::of(k).a).collect(), 2).unwrap()))), tokens: vec![], keys: keys().iter().map(|k| k.verifying_key()).collect(), genesis } }
/// Child process: `account=commitment,..`, `n`, folder. `n` fresh relays, each with its own door and log file. Ends when its input closes.
fn relays(a: &[String]) {
    let (n, dir): (usize, PathBuf) = (a[1].parse().unwrap(), a[2].clone().into());
    let g: std::collections::HashMap<_, _> = a[0].split(',').map(|x| x.split_once('=').unwrap()).map(|(k, v)| (k.to_string(), v.to_string())).collect();
    zk::k_spend();
    zk::k_fresh();
    let p = params(g);
    if let Some(s) = &p.seals { s.verify(attest::Shape::Spend, &[], &[]); } // builds the key and the ring's share from scratch
    for i in 0..n {
        let r = Arc::new(Mutex::new(Relay::open(0, keys()[0].clone(), p.clone(), &dir.join(format!("log{i}"))).unwrap()));
        if let Ok(k) = std::env::var("SLOTS") { r.lock().unwrap().gate = Arc::new(zkproto::gate::Gate::new(k.parse().unwrap())); }
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        println!("{}", l.local_addr().unwrap());
        std::thread::spawn(move || for s in l.incoming().flatten() {
            let r = r.clone();
            std::thread::spawn(move || { if let Some(m) = read_msg(&s) { let _ = write_msg(&s, &Relay::serve(&r, &m)); } });
        });
    }
    let _ = std::io::stdin().read(&mut [0]);
}
struct One(SocketAddr);
impl Net for One { fn call(&self, _: usize, m: &Msg) -> Option<Msg> { let s = TcpStream::connect(self.0).ok()?; s.set_read_timeout(Some(Duration::from_secs(30))).ok()?; write_msg(&s, m).ok()?; read_msg(&s) } }
struct Mem(Vec<Mutex<Relay>>);
impl Net for Mem { fn call(&self, i: usize, m: &Msg) -> Option<Msg> { Some(Relay::serve(&self.0[i], m)) } }
/// CPU time used by the process so far (s)
fn cpu(pid: u32) -> f64 {
    let o = Command::new("ps").args(["-o", "cputime=", "-p", &pid.to_string()]).output().unwrap().stdout;
    String::from_utf8(o).unwrap().trim().split([':', '-']).fold(0., |a, x| a * 60. + x.parse::<f64>().unwrap())
}
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    if a.first().map_or(false, |x| x == "relay") { return relays(&a[1..]); }
    let mut c: Vec<_> = (0..WHO).map(|_| Client::new(8 * RESV as u64)).collect();
    let p = params(c.iter().map(|c| (c.acct(), c.commitment())).collect());
    let net = Mem((0..4).map(|i| Mutex::new(Relay::new(i, keys()[i].clone(), p.clone()))).collect());
    let all = p.genesis.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(",");
    let t = Instant::now();
    let set: Vec<_> = std::thread::scope(|s| { let hs: Vec<_> = c.iter_mut().map(|c| { let (net, p) = (&net, &p); s.spawn(move || (0..RESV).map(|_| c.reserve(net, p, p.all()).unwrap()).collect::<Vec<_>>()) }).collect(); hs.into_iter().flat_map(|h| h.join().unwrap()).collect() });
    let ms: Vec<_> = std::thread::scope(|s| { let hs: Vec<_> = c.iter().map(|c| { let set = &set; s.spawn(move || (0..RESV * 8).map(|i| c.spend_msg(i / 8, i % 8, "event", set).unwrap()).collect::<Vec<_>>()) }).collect(); hs.into_iter().flat_map(|h| h.join().unwrap()).collect() });
    println!("path: {}", if p.seals.is_some() { "signature inside" } else { "shared list" });
    println!("{MSGS} SPENDs prepared ({:.0} s); message {} bytes", t.elapsed().as_secs_f64(), ms[0].0.encode().len());

    // (name, clients in the closed loop) or (name, requests/s in the open loop)
    enum Load { Closed(usize), Open(f64), Ping(usize) }
    let plan: Vec<_> = [Load::Ping(64)].into_iter().chain(std::env::var("ONLY").map_or(vec![1, 4, 16, 64, 128], |x| vec![x.parse().unwrap()]).into_iter().map(Load::Closed)).collect();
    let dir = std::env::temp_dir().join(format!("zkp-load-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut child = Command::new(std::env::current_exe().unwrap()).args(["relay", &all, &((plan.len() + 4) * ROUNDS).to_string(), dir.to_str().unwrap()]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    let mut at = std::io::BufReader::new(child.stdout.take().unwrap()).lines().map(|l| l.unwrap().parse::<SocketAddr>().unwrap());
    let mut run = |load: &Load| -> f64 {
        let (mut v, mut busy, mut work) = (vec![], 0., 0.);
        for _ in 0..ROUNDS {
            let net = One(at.next().unwrap());
            for x in c.iter().flat_map(|c| &c.certs) { assert_eq!(net.call(0, x).unwrap().head, "200 OK"); }
            for s in &ms[0].3 { s.upload(&net, &[0]); }
            let (next, got, w, t0) = (AtomicUsize::new(0), Mutex::new(vec![]), cpu(child.id()), Instant::now());
            let one = |i: usize, from: Instant| {
                let r = if matches!(load, Load::Ping(_)) { net.call(0, &Msg::new("DESCRIBE x")).map(|_| ()) } else { net.call(0, &ms[i].0).filter(|r| r.head == "200 ACK" && p.sig_ok(0, &ms[i].1, r.get("sig").unwrap_or(""))).map(|_| ()) };
                assert!(r.is_some(), "request {i} was not approved");
                got.lock().unwrap().push(from.elapsed().as_secs_f64() * 1e3);
            };
            std::thread::scope(|s| match load {
                Load::Closed(k) | Load::Ping(k) => for _ in 0..*k { s.spawn(|| loop { let i = next.fetch_add(1, SeqCst); if i >= MSGS { break; } one(i, Instant::now()); }); },
                Load::Open(rate) => { let mut at = t0 + Duration::from_millis(5); for i in 0..MSGS {
                    at += Duration::from_secs_f64(-(1. - rand::random::<f64>()).ln() / rate); // Poisson arrivals
                    let one = &one;
                    s.spawn(move || { std::thread::sleep(at.saturating_duration_since(Instant::now())); one(i, at); }); // sending late counts as waiting too
                } }
            });
            (busy, work) = (busy + t0.elapsed().as_secs_f64(), work + cpu(child.id()) - w);
            v.extend(got.into_inner().unwrap());
        }
        v.sort_by(|a, b| a.total_cmp(b));
        let (q, rate) = (|x: usize| v[(v.len() - 1) * x / 100], v.len() as f64 / busy);
        let name = match load { Load::Closed(k) => format!("{k} clients, nonstop"), Load::Ping(k) => format!("control: a request without a proof, {k}"), Load::Open(r) => format!("{r:.0} requests per second") };
        println!("{name:<28}{rate:>7.0}/s   median {:>6.1}  95% {:>6.1}  99% {:>6.1} ms   relay CPU {:>5.2} ms/request", q(50), q(95), q(99), work * 1e3 / v.len() as f64);
        rate
    };
    let top = plan.iter().map(|l| (matches!(l, Load::Closed(_)), run(l))).filter(|x| x.0).map(|x| x.1).fold(0., f64::max);
    println!("at most {top:.0} SPEND/s; below, 25, 50, 75 and 90% of that arrive at random intervals");
    for x in [0.25, 0.5, 0.75, 0.9] { run(&Load::Open(top * x)); }
    drop(child.stdin.take());
    child.wait().unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
}
