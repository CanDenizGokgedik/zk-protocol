//! How much time do guards add to a one-time entry? One site and three guards (`F=1`: two guards must acknowledge); every connection has a round-trip delay of `MS`.
//! Measured from writing the record to the site's disk until it is visible at two guards (without the proof). `N` entries; first one by one, then with 8 threads.
//! Loopback; the delay is simulated, bandwidth is not limited, all parties use the same disk.
use ed25519_dalek::SigningKey;
use std::{io::{Read, Write}, net::{TcpListener, TcpStream}, sync::{atomic::{AtomicU64, Ordering::SeqCst}, mpsc, Arc, Mutex}, time::{Duration, Instant}};
use zkproto::{chain::Book, guard::{self, Guards, PAD}, node::Network, wire::hex};
fn late(mut a: TcpStream, mut b: TcpStream, half: Duration) {
    let (tx, rx) = mpsc::channel::<(Instant, Vec<u8>)>();
    std::thread::spawn(move || { while let Ok((t, x)) = rx.recv() { std::thread::sleep((t + half).saturating_duration_since(Instant::now())); if b.write_all(&x).is_err() { break; } } let _ = b.shutdown(std::net::Shutdown::Both); });
    std::thread::spawn(move || { let mut b = vec![0; 1 << 16]; while let Ok(n) = a.read(&mut b) { if n == 0 || tx.send((Instant::now(), b[..n].to_vec())).is_err() { break; } } });
}
fn main() {
    let n: usize = std::env::var("N").map_or(80, |x| x.parse().unwrap());
    let list: Vec<u64> = std::env::var("MS").map_or(vec![0, 50], |x| vec![x.parse().unwrap()]);
    for ms in list {
        let d = std::env::temp_dir().join(format!("zkp-guard-{ms}-{}", std::process::id()));
        std::fs::create_dir(&d).unwrap();
        let keys: Vec<_> = (0..4u8).map(|i| if i == 0 { guard::key(&[9; 32]) } else { SigningKey::from_bytes(&[i; 32]) }).collect();
        let (mut real, mut at) = (vec![], vec![]);
        for k in &keys {
            let (r, f) = (TcpListener::bind("127.0.0.1:0").unwrap(), TcpListener::bind("127.0.0.1:0").unwrap());
            let (to, half) = (r.local_addr().unwrap(), Duration::from_micros(ms * 500));
            at.push(format!("{}@{}", hex(k.verifying_key().as_bytes()), f.local_addr().unwrap()));
            std::thread::spawn(move || for a in f.incoming().flatten() { let Ok(b) = TcpStream::connect(to) else { continue }; for s in [&a, &b] { s.set_nodelay(true).unwrap(); } late(a.try_clone().unwrap(), b.try_clone().unwrap(), half); late(b, a, half); });
            real.push(r);
        }
        let net = Network::parse(&Network::text(1, zkproto::web::today(), &at, &[]).unwrap()).unwrap();
        let mut real = real.into_iter();
        let mine = real.next().unwrap();
        for (i, l) in real.enumerate() { let (net, k, f) = (net.clone(), keys[i + 1].clone(), d.join(format!("copy{i}"))); std::thread::spawn(move || guard::run(net, k, &f, l)); }
        let (log, tip) = (d.join("used"), Arc::new(AtomicU64::new(0)));
        let book = Mutex::new(Book::open(&log).unwrap().0);
        let t2 = tip.clone();
        let g = Guards::start(net, keys[0].clone(), &log, move || t2.load(SeqCst), mine).unwrap();
        while !g.ready() {}
        let enter = || {
            { let mut b = book.lock().unwrap(); b.add(&("x".repeat(PAD - 1) + "\n")).unwrap(); tip.store(b.count(), SeqCst); }
            let t = Instant::now();
            while !g.kept() {}
            t.elapsed().as_secs_f64() * 1e3
        };
        enter();
        for w in [1, 8] {
            let (all, t) = (Mutex::new(vec![]), Instant::now());
            std::thread::scope(|s| for _ in 0..w { s.spawn(|| for _ in 0..n / w { let x = enter(); all.lock().unwrap().push(x); }); });
            let (mut v, s) = (all.into_inner().unwrap(), t.elapsed().as_secs_f64());
            v.sort_by(f64::total_cmp);
            println!("round trip {ms} ms, {w} at once: added time median {:.0} ms, 95% {:.0} ms, max {:.0} ms; {:.0} entries/s", v[v.len() / 2], v[v.len() * 95 / 100], v[v.len() - 1], v.len() as f64 / s);
        }
        let _ = std::fs::remove_dir_all(&d);
    }
}
