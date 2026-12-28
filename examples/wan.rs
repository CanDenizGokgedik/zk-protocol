//! How long does a payment take on a network with delays? 12 relays in 12 cities; client and relays use the real code and the real encrypted connection.
//! The line in between imitates one-way delay, TCP's setup round trip and, optionally, jitter and packet loss. The times are **estimates** from distance, not measurements on the internet.
//! Payments use the list-free path (signature inside). LIST=1: the old path with a shared list; the time spent waiting for the list is not measured there.
//! On a new connection a request takes three round trips (TCP, handshake, request), on one opened in advance one. `ROUNDS=1` (default 2): payments per city. A run takes a few minutes, mostly preparing proofs.
use ed25519_dalek::SigningKey;
use std::{io::{Read, Write}, net::{Shutdown, TcpListener, TcpStream}, sync::{atomic::{AtomicBool, Ordering::SeqCst}, mpsc, Arc, Mutex}, time::{Duration, Instant}};
use zkproto::{attest::{self, Ring, Seals}, client::*, geo::*, link::Link, node::{self, Hidden, Network, Warm}, relay::*, wire::*, zk};

/// On a bad line: packet loss and mean jitter (as a fraction of the delay)
const LOSS: f64 = 0.01;
const JITTER: f64 = 0.1;
const MSS: usize = 1448;
fn key(i: usize) -> SigningKey { SigningKey::from_bytes(&[i as u8 + 1; 32]) }
fn sec(ms: f64) -> Duration { Duration::from_secs_f64(ms / 1e3) }
/// The line to `to`. The client's first byte can leave one round trip after the connection is made.
fn wire(to: String, rtt: f64, rough: Arc<AtomicBool>) -> String {
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let at = l.local_addr().unwrap().to_string();
    std::thread::spawn(move || for a in l.incoming().flatten() {
        let Ok(b) = TcpStream::connect(&to) else { continue };
        let bad = rough.load(SeqCst);
        let slip = move || if bad { -(1. - rand::random::<f64>()).ln() * JITTER * rtt / 2. } else { 0. };
        let lost = move |packets: usize| bad && rand::random::<f64>() > (1. - LOSS).powi(packets as i32);
        // a lost SYN is repeated after a second
        let open = Instant::now() + sec(rtt + 2. * slip() + if lost(2) { 1000. } else { 0. });
        for (mut x, mut y, up) in [(a.try_clone().unwrap(), b.try_clone().unwrap(), true), (b, a, false)] {
            let (tx, rx) = mpsc::channel::<(Instant, Vec<u8>)>();
            std::thread::spawn(move || {
                let (mut b, mut last) = (vec![0; 1 << 16], open);
                while let Ok(n @ 1..) = x.read(&mut b) {
                    let from = if up { Instant::now().max(open) } else { Instant::now() };
                    // a lost packet is repeated after the timeout (round trip + 200 ms); those behind it wait for it
                    let due = from + sec(rtt / 2. + slip() + if lost(n.div_ceil(MSS)) { rtt + 200. } else { 0. });
                    last = if up { due.max(last) } else { due };
                    if tx.send((last, b[..n].to_vec())).is_err() { break; }
                }
            });
            std::thread::spawn(move || {
                let mut end = Instant::now();
                for (due, b) in rx { end = end.max(due); std::thread::sleep(end.saturating_duration_since(Instant::now())); if y.write_all(&b).is_err() { break; } }
                let _ = y.shutdown(Shutdown::Write);
            });
        }
    });
    at
}
struct Near<'a>(&'a [Arc<Mutex<Relay>>]);
impl Net for Near<'_> { fn call(&self, i: usize, m: &Msg) -> Option<Msg> { Some(Relay::serve(&self.0[i], m)) } }
fn row(name: &str, how: &str, v: &mut Vec<f64>) {
    v.sort_by(f64::total_cmp);
    println!("{name:<30}{how:<8}{:>8.0}{:>8.0}{:>8.0}{:>8.0}", v.iter().sum::<f64>() / v.len() as f64, v[v.len() / 2], v[(v.len() - 1) * 9 / 10], v[v.len() - 1]);
}
fn main() {
    let (n, f, q) = (12, 1, 3);
    let rounds: usize = std::env::var("ROUNDS").map_or(2, |x| x.parse().unwrap());
    assert!((1..=2).contains(&rounds)); // a reservation has 8 rights: 2 rounds x 4 cases
    let mut us: Vec<_> = (0..n).map(|_| Client::new(200)).collect();
    let p = Params { n, f, q, cap: 1 << zk::DEPTH, fee: 4, seals: std::env::var("LIST").is_err().then(|| Arc::new(Seals::only(Ring::new((0..n).map(|i| attest::Key::of(&key(i)).a).collect(), f + 1).unwrap()))), tokens: vec![], keys: (0..n).map(|i| key(i).verifying_key()).collect(), genesis: us.iter().map(|c| (c.acct(), c.commitment())).collect() };
    let dir = std::env::temp_dir().join(format!("zkp-wan-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let rough = Arc::new(AtomicBool::new(false));
    let grid = |at: Vec<String>| -> Vec<Vec<String>> { (0..n).map(|c| (0..n).map(|i| wire(at[i].clone(), rtt(c, i), rough.clone())).collect()).collect() };
    // payment relays: encrypted connection, real processing, disk
    let relays: Vec<_> = (0..n).map(|i| Arc::new(Mutex::new(Relay::open(i, key(i), p.clone(), &dir.join(i.to_string())).unwrap()))).collect();
    let near_by = Near(&relays);
    let pay = grid(relays.iter().enumerate().map(|(i, r)| {
        let (l, r) = (TcpListener::bind("127.0.0.1:0").unwrap(), r.clone());
        let at = l.local_addr().unwrap().to_string();
        std::thread::spawn(move || for s in l.incoming().flatten() { let r = r.clone(); std::thread::spawn(move || { let Ok(mut c) = Link::accept(Box::new(s), "wan", &key(i)) else { return }; let Ok(m) = c.hear() else { return }; let _ = c.say(&Relay::serve(&r, &m)); }); });
        at
    }).collect());
    // relays of the job network: each reaches the others over a delayed line too
    let ls: Vec<_> = (0..n).map(|_| TcpListener::bind("127.0.0.1:0").unwrap()).collect();
    let job = grid(ls.iter().map(|l| l.local_addr().unwrap().to_string()).collect());
    let net = Network::parse(&Network::text(f, zkproto::web::today(), &(0..n).map(|i| format!("{}@{}", hex(p.keys[i].as_bytes()), job[0][i])).collect::<Vec<_>>(), &[]).unwrap()).unwrap();
    let seen_from = |c: usize| Network { at: job[c].clone(), ..net.clone() };
    for (i, l) in ls.into_iter().enumerate() { let (net, log) = (seen_from(i), dir.join(format!("job{i}"))); std::thread::spawn(move || node::relay(net, key(i), &log, l).unwrap()); }

    let (com, menu) = (committee(q), menu(4, q));
    let zone = |z: usize, c: usize| match z { 0 => com, 1 => pick_zone(&menu, &(0..n).map(|i| rtt(c, i)).collect::<Vec<_>>(), q).unwrap(), _ => p.all() };
    let t = Instant::now();
    let mut set = vec![];
    for z in 0..3 { set.extend(std::thread::scope(|s| us.iter_mut().enumerate().map(|(c, u)| { let (net, p) = (&near_by, &p); s.spawn(move || u.reserve(net, p, zone(z, c)).unwrap()) }).collect::<Vec<_>>().into_iter().map(|h| h.join().unwrap()).collect::<Vec<_>>())); }
    let ms: Vec<Vec<_>> = std::thread::scope(|s| us.iter().map(|u| { let set = &set; s.spawn(move || (0..3 * 4 * rounds).map(|k| u.spend_msg(k % 3, k / 3, &format!("event{k}"), set).unwrap()).collect::<Vec<_>>()) }).collect::<Vec<_>>().into_iter().map(|h| h.join().unwrap()).collect());
    for s in &ms[0][0].3 { s.upload(&near_by, &(0..n).collect::<Vec<_>>()); }
    println!("{} SPENDs prepared ({:.0} s). {rounds} payments per city, ms\n", 12 * ms[0].len(), t.elapsed().as_secs_f64());

    let names = ["fixed committee, 3/4", "shared menu, 3/4", "whole network, 7/12", "whole network, 11/12"];
    for (bad, warm) in [(false, false), (false, true), (true, false), (true, true)] {
        rough.store(bad, SeqCst);
        if !warm { println!("{}\n{:<38}{:>8}{:>8}{:>8}{:>8}", if bad { "\n-- jitter and 1% packet loss --" } else { "-- clean line --" }, "", "avg", "median", "%90", "max"); }
        let how = if warm { "ready" } else { "new" };
        let mut got = vec![vec![]; 4];
        for r in 0..rounds { for c in 0..n { for z in 0..3 {
            let (m, stmt, _, sets) = &ms[c][((r * 4 + bad as usize * 2 + warm as usize) * 3) + z];
            let who = near(c, zone(z, c));
            let way = Warm::new(n, |i| Link::dial(Box::new(TcpStream::connect(&pay[c][i]).map_err(|e| e.to_string())?), "wan", &p.keys[i]).map_err(|e| e.to_string()));
            if warm { way.warm(&who); }
            let t = Instant::now();
            let ok = collect_set(&way, &p, &who, m, stmt, sets, &mut |k| { for (j, need) in if z < 2 { vec![(z, q)] } else { vec![(2, (n + f) / 2 + 1), (3, n - f)] } { if k == need { got[j].push(t.elapsed().as_secs_f64() * 1e3); } } }).0;
            assert_eq!(ok.len(), who.len());
        } } }
        for (j, v) in got.iter_mut().enumerate() { row(names[j], how, v); }
        // when received money can be spent again: spreading the certificate, then nonce and share from f+1 random relays
        if let Some(s) = &p.seals {
            let (mut all, mut only) = (vec![], vec![]);
            for r in 0..rounds { for c in 0..n {
                let way = Warm::new(n, |i| Link::dial(Box::new(TcpStream::connect(&pay[c][i]).map_err(|e| e.to_string())?), "wan", &p.keys[i]).map_err(|e| e.to_string()));
                if warm { way.warm(&(0..n).collect::<Vec<_>>()); }
                let t = Instant::now();
                assert!(collect_set(&way, &p, &(0..n).collect::<Vec<_>>(), &us[c].certs[r], "", &[], &mut |_| ()).1.len() == n);
                let sent = t.elapsed();
                if warm { way.warm(&(0..n).collect::<Vec<_>>()); }
                let u = Instant::now();
                joint_seal(&way, &p, s, RESERVED, us[c].resv[r].r).unwrap();
                only.push(u.elapsed().as_secs_f64() * 1e3);
                all.push((sent + u.elapsed()).as_secs_f64() * 1e3); // the time of connections opened in advance is not counted
            } }
            row("certificate + joint signature", how, &mut all);
            row("  joint signature only", how, &mut only);
        }
        // job: only the network's part, with a request without a proof. A vote needs the 11 relays other than the entry.
        let (mut open, mut hid) = (vec![], vec![]);
        for r in 0..rounds { for c in 0..n {
            let net = seen_from(c);
            let h = Hidden::new(&net, ((r * n + c + 1) as u64).into()).unwrap();
            let entry = h.entry;
            for (v, way) in [(&mut open, Warm::new(n, |i| net.link(i))), (&mut hid, Warm::new(n, move |i| h.path(i)))] {
                let to: Vec<_> = (0..n).filter(|i| *i != entry).collect();
                if warm { way.warm(&to); }
                let t = Instant::now();
                std::thread::scope(|s| for &i in &to { let way = &way; s.spawn(move || assert!(way.call(i, &Msg::new("TICK zkp://net/x")).is_some())); });
                v.push(t.elapsed().as_secs_f64() * 1e3);
            }
        } }
        row("job, direct, 11 answers", how, &mut open);
        row("job, through the entry, 11 answers", how, &mut hid);
    }
    let _ = std::fs::remove_dir_all(&dir);
}
