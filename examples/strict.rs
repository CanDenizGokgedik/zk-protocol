//! The cost of strict mode (`--strict`): four real payment relays on one machine, loopback TCP, a real disk. Certificates (`CERT FINAL`) are sent because they are cheap to prepare.
//! COPIES=1: in strict mode relays keep copies of each other's logs too (`--copies`).
//! There is no network delay: on a real network each answer takes one more round trip to the `n-1-f`-th nearest relay. The two modes take turns, `ROUNDS` times.
use ed25519_dalek::{Signer, SigningKey};
use std::{net::TcpListener, sync::{atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst}, Mutex}, time::{Duration, Instant}};
use zkproto::{attest::card, cash::*, client::{cert, Net}, door::Limits, wire::*};
fn key(i: usize) -> SigningKey { SigningKey::from_bytes(&[i as u8 + 1; 32]) }
fn rnd() -> ark_bn254::Fr { ark_ff::UniformRand::rand(&mut rand::rngs::OsRng) }
fn main() {
    let (rounds, secs) = (std::env::var("ROUNDS").map_or(3, |x| x.parse().unwrap()), 4);
    for round in 0..rounds { for strict in [round % 2 == 1, round % 2 == 0] {
        let d = std::env::temp_dir().join(format!("zkp-strict-{}-{round}-{strict}", std::process::id()));
        std::fs::create_dir(&d).unwrap();
        let ls: Vec<_> = (0..4).map(|_| TcpListener::bind("127.0.0.1:0").unwrap()).collect();
        let at: Vec<_> = ls.iter().enumerate().map(|(i, l)| format!("{}@{}", card(&key(i)), l.local_addr().unwrap())).collect();
        let c = Cash::parse(&Cash::text(1, zkproto::web::today(), &at, &[]).unwrap()).unwrap();
        for (i, l) in ls.into_iter().enumerate() { let (c, log) = (c.clone(), d.join(format!("log{i}"))); std::thread::spawn(move || relay_with(c, key(i), &log, l, Limits { strict, copies: strict && std::env::var("COPIES").is_ok(), ..Default::default() }).unwrap()); }
        while (0..4).any(|i| c.net.call(i, &Msg::new("DESCRIBE x")).map_or(true, |a| a.head != "200 OK")) { std::thread::sleep(Duration::from_millis(100)); }
        for clients in [1, 8] {
            let (stop, took, busy) = (AtomicBool::new(false), Mutex::new(vec![]), AtomicUsize::new(0));
            let t = Instant::now();
            std::thread::scope(|s| {
                for _ in 0..clients { s.spawn(|| while !stop.load(SeqCst) {
                    let (nf, x) = (fr(rnd()), fr(rnd()));
                    let g = cert(&(0..3).map(|j| (j, hex(&key(j).sign(zkproto::relay::spend_stmt(&nf, &x, 15).as_bytes()).to_bytes()))).collect::<Vec<_>>());
                    let m = Msg::new("CERT x").with("kind", "FINAL").with("nf", nf).with("x", x).with("zone", "15").with("cert", g);
                    let t = Instant::now();
                    let a = c.net.call(0, &m).unwrap();
                    if a.head.starts_with("503 BUSY") { busy.fetch_add(1, SeqCst); continue; } // a full relay asks for work; counted separately
                    assert_eq!(a.head, "200 OK");
                    took.lock().unwrap().push(t.elapsed().as_secs_f64() * 1e3);
                }); }
                std::thread::sleep(Duration::from_secs(secs));
                stop.store(true, SeqCst);
            });
            let mut v = took.into_inner().unwrap();
            v.sort_by(f64::total_cmp);
            println!("{} {clients:3} clients: {:6.0}/s  p50 {:6.1} ms  p99 {:6.1} ms  turned away {}", if strict { "strict" } else { "normal" }, v.len() as f64 / t.elapsed().as_secs_f64(), v[v.len() / 2], v[v.len() * 99 / 100], busy.into_inner());
        }
        let _ = std::fs::remove_dir_all(&d);
    } }
}
