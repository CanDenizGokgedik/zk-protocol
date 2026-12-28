//! How much memory does a relay need to start? A log of `N` (40,000) certificates is written and opened twice: the first time the log is compacted, the second time it is short.
//! Counts the bytes allocated by this process (not what the operating system shows). What remains after the peak is the relay's state.
use ed25519_dalek::{Signer, SigningKey};
use std::{alloc::{GlobalAlloc, Layout, System}, sync::{atomic::{AtomicUsize, Ordering::SeqCst}, Mutex}, time::Instant};
use zkproto::{client::cert, relay::*, wire::*, attest::card, cash::Cash};
struct Count;
static NOW: AtomicUsize = AtomicUsize::new(0);
static TOP: AtomicUsize = AtomicUsize::new(0);
fn up(n: usize) { TOP.fetch_max(NOW.fetch_add(n, SeqCst) + n, SeqCst); }
unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 { up(l.size()); System.alloc(l) }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) { NOW.fetch_sub(l.size(), SeqCst); System.dealloc(p, l) }
}
#[global_allocator]
static A: Count = Count;
fn key(i: usize) -> SigningKey { SigningKey::from_bytes(&[i as u8 + 1; 32]) }
fn rnd() -> ark_bn254::Fr { ark_ff::UniformRand::rand(&mut rand::rngs::OsRng) }
fn main() {
    let n: usize = std::env::var("N").map_or(40_000, |x| x.parse().unwrap());
    let d = std::env::temp_dir().join(format!("zkp-open-{}", std::process::id()));
    std::fs::create_dir(&d).unwrap();
    let at: Vec<_> = (0..4).map(|i| format!("{}@127.0.0.1:{}", card(&key(i)), i + 1)).collect();
    let net = Cash::parse(&Cash::text(1, zkproto::web::today(), &at, &[]).unwrap()).unwrap().net;
    let log = d.join("log");
    {
        let r = Mutex::new(Relay::open(0, key(0), net.p.clone(), &log).unwrap());
        std::thread::scope(|s| for _ in 0..32 { s.spawn(|| for _ in 0..n / 32 {
            let (nf, x) = (fr(rnd()), fr(rnd()));
            let g = cert(&(0..3).map(|j| (j, hex(&key(j).sign(spend_stmt(&nf, &x, 15).as_bytes()).to_bytes()))).collect::<Vec<_>>());
            let m = Msg::new("CERT x").with("kind", "FINAL").with("nf", nf).with("x", x).with("zone", "15").with("cert", g);
            while Relay::serve(&r, &m).head != "200 OK" { std::thread::yield_now(); }
        }); });
    }
    if let Ok(to) = std::env::var("KEEP") { std::fs::copy(&log, to).unwrap(); }
    for what in ["first", "second"] {
        if let (Ok(from), "first") = (std::env::var("LOG"), what) { std::fs::copy(from, &log).unwrap(); let _ = std::fs::remove_file(zkproto::tape::Tape::file(&log)); }
        let size = std::fs::metadata(&log).unwrap().len();
        let was = NOW.load(SeqCst);
        TOP.store(was, SeqCst);
        let t = Instant::now();
        let r = Relay::open(0, key(0), net.p.clone(), &log).unwrap();
        let mb = |x: usize| x as f64 / 1e6;
        println!("{what} opening: log {:.1} MB, peak {:.1} MB, remaining {:.1} MB, {:.1} s", size as f64 / 1e6, mb(TOP.load(SeqCst) - was), mb(NOW.load(SeqCst) - was), t.elapsed().as_secs_f64());
        drop(r);
    }
    println!("log hash {}", hex(&<sha2::Sha256 as sha2::Digest>::digest(std::fs::read(&log).unwrap())[..8]));
    let _ = std::fs::remove_dir_all(&d);
}
