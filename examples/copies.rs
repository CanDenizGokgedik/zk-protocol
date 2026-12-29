//! How long does copying and restoring a large log take? A log of `N` certificates (60,000 by default) is made, and four payment relays start with `--copies`.
//! MS=50: adds this round-trip delay (ms) to every connection to relay 0. Loopback TCP and a real disk; bandwidth is not limited.
use ed25519_dalek::{Signer, SigningKey};
use std::{io::{Read, Write}, net::{TcpListener, TcpStream}, sync::{mpsc, Mutex}, time::{Duration, Instant}};
use zkproto::{attest::card, cash::*, client::{cert, Net}, door::Limits, relay::*, wire::*};
fn key(i: usize) -> SigningKey { SigningKey::from_bytes(&[i as u8 + 1; 32]) }
fn rnd() -> ark_bn254::Fr { ark_ff::UniformRand::rand(&mut rand::rngs::OsRng) }
/// Passes the bytes on half a round trip late; order and speed are kept.
fn late(mut a: TcpStream, mut b: TcpStream, half: Duration) {
    let (tx, rx) = mpsc::channel::<(Instant, Vec<u8>)>();
    std::thread::spawn(move || { while let Ok((t, x)) = rx.recv() { std::thread::sleep((t + half).saturating_duration_since(Instant::now())); if b.write_all(&x).is_err() { break; } } let _ = b.shutdown(std::net::Shutdown::Both); });
    std::thread::spawn(move || { let mut b = vec![0; 1 << 16]; while let Ok(n) = a.read(&mut b) { if n == 0 || tx.send((Instant::now(), b[..n].to_vec())).is_err() { break; } } });
}
fn main() {
    let n: usize = std::env::var("N").map_or(60_000, |x| x.parse().unwrap());
    let half = Duration::from_micros(std::env::var("MS").map_or(0, |x| x.parse::<u64>().unwrap()) * 500);
    let d = std::env::temp_dir().join(format!("zkp-copies-{}", std::process::id()));
    std::fs::create_dir(&d).unwrap();
    let ls: Vec<_> = (0..4).map(|_| TcpListener::bind("127.0.0.1:0").unwrap()).collect();
    let mut at: Vec<_> = ls.iter().map(|l| l.local_addr().unwrap()).collect();
    let (real, front) = (at[0], TcpListener::bind("127.0.0.1:0").unwrap());
    if !half.is_zero() {
        at[0] = front.local_addr().unwrap();
        std::thread::spawn(move || for a in front.incoming().flatten() { let b = TcpStream::connect(real).unwrap(); for s in [&a, &b] { s.set_nodelay(true).unwrap(); } late(a.try_clone().unwrap(), b.try_clone().unwrap(), half); late(b, a, half); });
    }
    let c = Cash::parse(&Cash::text(1, zkproto::web::today(), &at.iter().enumerate().map(|(i, a)| format!("{}@{a}", card(&key(i)))).collect::<Vec<_>>(), &[]).unwrap()).unwrap();
    let log = d.join("log0");
    let t = Instant::now();
    let r = Mutex::new(Relay::open(0, key(0), c.net.p.clone(), &log).unwrap());
    std::thread::scope(|s| for _ in 0..32 { s.spawn(|| for _ in 0..n / 32 {
        let (nf, x) = (fr(rnd()), fr(rnd()));
        let g = cert(&(0..3).map(|j| (j, hex(&key(j).sign(spend_stmt(&nf, &x, 15).as_bytes()).to_bytes()))).collect::<Vec<_>>());
        let m = Msg::new("CERT x").with("kind", "FINAL").with("nf", nf).with("x", x).with("zone", "15").with("cert", g);
        while Relay::serve(&r, &m).head != "200 OK" { std::thread::sleep(Duration::from_millis(1)); } // a full relay asks for work; wait
    }); });
    drop(r);
    println!("{n} certificates written in {:.0} s", t.elapsed().as_secs_f64());
    for (i, l) in ls.into_iter().enumerate() { let (c, log) = (c.clone(), d.join(format!("log{i}"))); std::thread::spawn(move || relay_with(c, key(i), &log, l, Limits { copies: true, ..Default::default() }).unwrap()); }
    while c.net.call(0, &Msg::new("DESCRIBE x")).is_none_or(|a| a.head != "200 OK") { std::thread::sleep(Duration::from_millis(20)); }
    let (t, size) = (Instant::now(), std::fs::metadata(&log).unwrap().len());
    let mb = size as f64 / 1e6;
    let mut left = vec![1, 2, 3];
    while !left.is_empty() { left.retain(|j| !d.join(format!("log{j}.copy0.0")).exists()); std::thread::sleep(Duration::from_millis(10)); assert!(t.elapsed().as_secs() < 600); }
    let s = t.elapsed().as_secs_f64();
    println!("log {mb:.1} MB, round trip {:.0} ms: all three relays copied it in {s:.1} s ({:.2} MB/s each)", half.as_secs_f64() * 2e3, mb / s);
    let (t, to) = (Instant::now(), d.join("resync"));
    let got = zkproto::copy::restore(&c.net, &key(0), std::slice::from_ref(&to)).unwrap();
    println!("restore {:.1} s, {} records; identical: {}", t.elapsed().as_secs_f64(), got[0].1, std::fs::read(&to).unwrap() == std::fs::read(&log).unwrap());
    let _ = std::fs::remove_dir_all(&d);
}
