//! How long can a relay with `--strict --copies` not approve while its log is compacted? Two relays copy relay 0's log; new records are written during and after compaction
//! and each is expected to reach both copies. Prints the longest wait: with the new file copied in advance and without.
//! `N` (30,000) certificates, `MS` (50) round-trip delay. Loopback; the delay is simulated, bandwidth is not limited.
use ed25519_dalek::{Signer, SigningKey};
use std::{io::{Read, Write}, net::{TcpListener, TcpStream}, sync::{atomic::{AtomicBool, Ordering::SeqCst}, mpsc, Arc, Mutex}, time::{Duration, Instant}};
use zkproto::{attest::card, cash::*, client::cert, copy::{Copies, Owner}, link::Link, relay::*, wire::*};
fn key(i: usize) -> SigningKey { SigningKey::from_bytes(&[i as u8 + 1; 32]) }
fn rnd() -> ark_bn254::Fr { ark_ff::UniformRand::rand(&mut rand::rngs::OsRng) }
fn late(mut a: TcpStream, mut b: TcpStream, half: Duration) {
    let (tx, rx) = mpsc::channel::<(Instant, Vec<u8>)>();
    std::thread::spawn(move || { while let Ok((t, x)) = rx.recv() { std::thread::sleep((t + half).saturating_duration_since(Instant::now())); if b.write_all(&x).is_err() { break; } } let _ = b.shutdown(std::net::Shutdown::Both); });
    std::thread::spawn(move || { let mut b = vec![0; 1 << 16]; while let Ok(n) = a.read(&mut b) { if n == 0 || tx.send((Instant::now(), b[..n].to_vec())).is_err() { break; } } });
}
fn add(r: &Mutex<Relay>) {
    let (nf, x) = (fr(rnd()), fr(rnd()));
    let g = cert(&(0..3).map(|j| (j, hex(&key(j).sign(spend_stmt(&nf, &x, 15).as_bytes()).to_bytes()))).collect::<Vec<_>>());
    let m = Msg::new("CERT x").with("kind", "FINAL").with("nf", nf).with("x", x).with("zone", "15").with("cert", g);
    while Relay::serve(r, &m).head != "200 OK" { std::thread::sleep(Duration::from_millis(1)); }
}
fn main() {
    let n: usize = std::env::var("N").map_or(30_000, |x| x.parse().unwrap());
    let ms: u64 = std::env::var("MS").map_or(50, |x| x.parse().unwrap());
    for early in [false, true] {
        let d = std::env::temp_dir().join(format!("zkp-pause-{early}-{}", std::process::id()));
        std::fs::create_dir(&d).unwrap();
        let (real, front) = (TcpListener::bind("127.0.0.1:0").unwrap(), TcpListener::bind("127.0.0.1:0").unwrap());
        let (to, half) = (real.local_addr().unwrap(), Duration::from_micros(ms * 500));
        let at: Vec<_> = (0..4).map(|i| format!("{}@{}", card(&key(i)), if i == 0 { front.local_addr().unwrap().to_string() } else { format!("127.0.0.1:{i}") })).collect();
        std::thread::spawn(move || for a in front.incoming().flatten() { let b = TcpStream::connect(to).unwrap(); for s in [&a, &b] { s.set_nodelay(true).unwrap(); } late(a.try_clone().unwrap(), b.try_clone().unwrap(), half); late(b, a, half); });
        let net = Arc::new(Cash::parse(&Cash::text(1, zkproto::web::today(), &at, &[]).unwrap()).unwrap().net);
        let r = Arc::new(Mutex::new(Relay::open(0, key(0), net.p.clone(), &d.join("log0")).unwrap()));
        let own = Arc::new(Owner::new(&net.id, &key(0), vec![d.join("log0")]));
        { let (net, r, own) = (net.clone(), r.clone(), own.clone()); std::thread::spawn(move || for s in real.incoming().flatten() { let (net, r, own) = (net.clone(), r.clone(), own.clone()); std::thread::spawn(move || {
            let Ok(mut l) = Link::accept(Box::new(s), &net.id, &key(0)) else { return };
            while let Ok(m) = l.hear() { let n = r.lock().unwrap().tip(); if l.say(&own.answer(&net, 0, &m, n).unwrap_or_else(|e| Msg::new(&e))).is_err() { return; } }
        }); }); }
        std::thread::scope(|s| for _ in 0..32 { s.spawn(|| for _ in 0..n / 32 { add(&r); }); });
        let cs: Vec<_> = [1, 2].map(|i| Copies::start(net.clone(), i, key(i), &d.join(format!("log{i}")), 1)).into();
        let all = || { let n = r.lock().unwrap().tip(); for c in &cs { assert!(c.until(0, n, Duration::from_secs(120))); } };
        all();
        let (stop, worst, usual) = (AtomicBool::new(false), Mutex::new(0f64), Mutex::new(vec![]));
        let t = Instant::now();
        std::thread::scope(|s| {
            s.spawn(|| while !stop.load(SeqCst) { add(&r); let t = Instant::now(); all(); let x = t.elapsed().as_secs_f64(); let mut w = worst.lock().unwrap(); *w = w.max(x); usual.lock().unwrap().push(x); });
            std::thread::sleep(Duration::from_secs(2));
            let (a, b, _) = Relay::tidy_with(&r, |p| if early { own.prepare(0, p, Duration::from_secs(120)) }).unwrap();
            println!("{}: {:.1} MB -> {:.1} MB, compaction {:.1} s", if early { "copied in advance     " } else { "not copied in advance" }, a as f64 / 1e6, b as f64 / 1e6, t.elapsed().as_secs_f64() - 2.);
            std::thread::sleep(Duration::from_secs(3));
            all();
            std::thread::sleep(Duration::from_secs(2));
            stop.store(true, SeqCst);
        });
        let mut u = usual.into_inner().unwrap();
        u.sort_by(f64::total_cmp);
        println!("    longest wait {:.2} s, median {:.2} s", worst.into_inner().unwrap(), u[u.len() / 2]);
        let _ = std::fs::remove_dir_all(&d);
    }
}
