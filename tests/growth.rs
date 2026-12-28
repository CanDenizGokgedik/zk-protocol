//! Space per payment of records that can never be deleted: memory (live bytes) and log file.
use ark_bn254::Fr;
use ed25519_dalek::SigningKey;
use std::{alloc::*, fmt::Write, sync::{atomic::{AtomicUsize, Ordering::Relaxed}, Mutex}, time::Instant};
use zkproto::{relay::*, wire::*, zk};

struct Count;
static LIVE: AtomicUsize = AtomicUsize::new(0);
static TOP: AtomicUsize = AtomicUsize::new(0);
unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 { TOP.fetch_max(LIVE.fetch_add(l.size(), Relaxed) + l.size(), Relaxed); System.alloc(l) }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) { LIVE.fetch_sub(l.size(), Relaxed); System.dealloc(p, l) }
}
#[global_allocator]
static A: Count = Count;
/// The counter counts the whole process: tests run one after another.
static ALONE: Mutex<()> = Mutex::new(());

/// A log in the compact form of v0.66. Every 8 payments an account is renewed and a collection is made; two are passed on without touching the account.
fn old_log(pays: u64) -> String {
    let (mut t, id) = (String::new(), |k: u64, i: u64| fr(Fr::from((k << 40) + i + 1) * Fr::from(0x9e3779b97f4a7c15u64) * Fr::from(u64::MAX)));
    let accts = pays / 80;
    for g in 0..pays / 8 {
        if g % (pays / 160) == 0 { write!(t, "EPOCH zkp://net/local\nto: {}\n\n", 1 + g / (pays / 160) * 20).unwrap(); }
        let (a, seq) = (id(1, g % accts), 1 + 2 * (g / accts));
        write!(t, "OLD zkp://net/local\nkind: CLAIM\non: \nleaves: \nacct: {a}\nnew: {}\nseq: {seq}\n\n", id(2, g)).unwrap();
        write!(t, "DONE zkp://net/local\nsigma: {}\n\n", (0..8).map(|i| id(3, 8 * g + i)).collect::<Vec<_>>().join(",")).unwrap();
        write!(t, "OLD zkp://net/local\nkind: ROLL\non: 0\nleaves: {}\nacct: {a}\nnew: {}\nseq: {}\n\n", id(4, g), id(5, g), seq + 1).unwrap();
        for i in 0..8 { write!(t, "OLD zkp://net/local\nkind: PAID\non: 1\nleaves: {}\n\n", id(6, 8 * g + i)).unwrap(); }
        for i in 0..2 { write!(t, "PASSED zkp://net/local\nnf: {}\nx: {}\n\n", id(7, 2 * g + i), id(8, 2 * g + i)).unwrap(); }
    }
    write!(t, "EPOCH zkp://net/local\nto: 1000\n\n").unwrap();
    t
}

#[test]
fn permanent_records_stay_small() {
    let _alone = ALONE.lock().unwrap_or_else(|e| e.into_inner());
    let pays: u64 = std::env::var("PAYMENTS").map_or(16_000, |v| v.parse().unwrap());
    let sk = SigningKey::from_bytes(&[1; 32]);
    let p = Params { n: 4, f: 1, q: 3, cap: std::env::var("WINDOW").map_or(256, |v| v.parse().unwrap()), fee: 4, seals: None, tokens: vec![], keys: (1..5).map(|i| SigningKey::from_bytes(&[i; 32]).verifying_key()).collect(), genesis: Default::default() };
    let path = std::env::temp_dir().join(format!("zkp-growth-{}", std::process::id()));
    std::fs::write(&path, old_log(pays)).unwrap();
    let size = || std::fs::metadata(&path).unwrap().len() / pays;
    let before = size();
    drop(Relay::open(0, sk.clone(), p.clone(), &path).unwrap());
    let kept = std::fs::read(&path).unwrap();
    let (m, t) = (LIVE.load(Relaxed), Instant::now());
    let r = Mutex::new(Relay::open(0, sk, p, &path).unwrap());
    let (ram, disk) = ((LIVE.load(Relaxed) - m) as u64 / pays, size());
    let tape = std::fs::metadata(zkproto::tape::Tape::file(&path)).unwrap().len() / pays;
    println!("side file {tape} bytes/payment");
    println!("{pays} payments: file {before} -> {disk} bytes/payment, memory {ram} bytes/payment, startup {:.1?}", t.elapsed());
    assert!(disk <= 185 && ram <= 320, "{disk} {ram}");
    assert!(kept.split(|b| *b == b'\n').all(|l| l.len() < 256 * 68)); // a merged line is bounded too
    assert!(kept == std::fs::read(&path).unwrap()); // a compacted log does not get any shorter
    assert_eq!(r.lock().unwrap().records(), (pays as usize / 4, pays as usize));
    assert!(r.lock().unwrap().warm as u64 > pays && tape <= 90);
    for f in [&zkproto::tape::Tape::file(&path), &path] { std::fs::remove_file(f).unwrap(); }
}

/// A random log: account steps, payments, relistings, roots, epochs, beats. Produces only orders that can be accepted.
/// Returns (lines, leaves, accounts, hash of the notes passed on)
fn random_log(seed: u64) -> (String, Vec<(Kind, String)>, Vec<Msg>, String) {
    let mut passed: Vec<String> = vec![];
    let (mut t, mut z, mut c) = (String::new(), seed.wrapping_mul(0x9e3779b97f4a7c15) | 1, 0u64);
    let mut rnd = |n: u64| { z ^= z << 13; z ^= z >> 7; z ^= z << 17; z % n };
    let mut new = || { c += 1; fr(Fr::from(seed * 1_000_000 + c) * Fr::from(u64::MAX) * Fr::from(u64::MAX)) };
    let old = |k: &str, on: &str, l: &str| Msg::new("OLD zkp://net/local").with("kind", k).with("on", on).with("leaves", l);
    let (mut e, mut tick, mut paid, mut leaves) = (0, 0, vec![], vec![]);
    let mut accts: Vec<(String, u64, String)> = (0..3).map(|_| (new(), 0, fr(Fr::from(0u64)))).collect();
    let mut last: Vec<Option<Msg>> = vec![None; 3];
    for _ in 0..400 {
        let m = match rnd(20) {
            0..=5 => { // a vote; usually followed by its certificate
                let (i, roll) = (rnd(3) as usize, rnd(2) == 0);
                if accts[i].1 == 0 && roll { continue; }
                let (n, marks) = (new(), (0..if roll { 1 } else { 8 }).map(|_| new()).collect::<Vec<_>>().join(","));
                let a = &mut accts[i];
                let vote = last[i].take().unwrap_or_else(|| {
                    let m = Msg::new(if roll { "ROLL zkp://net/x" } else { "CLAIM zkp://net/x" }).with("acct", &a.0).with("old", &a.2).with("new", &n).with("seq", (a.1 + 1).to_string()).with("sigma", marks).with("acc", fr(Fr::from(0u64))).with("com", &n).with("proof", "").with("fresh", "").with("rfresh", "");
                    let m = if roll { m.with("r", &n).with("now", e.to_string()).with("rcom", &n).with("mode", "SLOTS") } else { m };
                    t += &m.encode();
                    m
                });
                if rnd(4) == 0 { last[i] = Some(vote); continue; }
                (a.1, a.2) = (a.1 + 1, vote.get("new").unwrap().into());
                let roll = vote.head.starts_with("ROLL");
                let l = if roll { new() } else { String::new() };
                if roll { leaves.push((RESERVED, l.clone())); }
                old(if roll { "ROLL" } else { "CLAIM" }, if roll { "0" } else { "" }, &l).with("acct", &a.0).with("new", &a.2).with("seq", a.1.to_string())
            }
            6..=10 => { let l = new(); paid.push(l.clone()); leaves.push((CLOSED, l.clone())); old("PAID", "1", &l) }
            11..=12 if !paid.is_empty() => old("PAID", "1", &paid[rnd(paid.len() as u64) as usize]),
            13 => { let l = new(); leaves.push((CLOSED, l.clone())); old("FINAL", "1", &l) }
            14 => { let l = new(); leaves.push((ROOTS, l.clone())); old("HEAD", "2", &l) }
            15 => { let (n, x) = (new(), new()); passed.push(n.clone() + &x); Msg::new("PASSED zkp://net/local").with("nf", n).with("x", x) }
            16 => Msg::new("DONE zkp://net/local").with("sigma", format!("{},{}", new(), new())),
            17 => Msg::new("DONE zkp://net/local").with("sigma", new()).with("now", e.to_string()),
            18 => { e += 1 + rnd(130); Msg::new("EPOCH zkp://net/local").with("to", e.to_string()) }
            _ => { tick += 1; Msg::new("TICK zkp://net/local").with("to", tick.to_string()) }
        };
        t += &m.encode();
    }
    // the last vote of every account: the same request is approved again, another one conflicts
    passed.sort();
    (t, leaves, accts.iter().map(|a| Msg::new("CLAIM zkp://net/x").with("acct", &a.0).with("old", &a.2).with("new", "").with("seq", a.1.to_string()).with("sigma", (0..8).map(|i| fr(Fr::from(i as u64))).collect::<Vec<_>>().join(","))).collect(), hex(&<sha2::Sha256 as sha2::Digest>::digest(passed.join("\n"))))
}
/// The relay's state as visible from outside
fn view(r: &Mutex<Relay>, leaves: &[(Kind, String)], accts: &[Msg]) -> Vec<String> {
    let ask = |m: Msg| Relay::serve(r, &m).encode();
    let mut v = { let r = r.lock().unwrap(); vec![format!("{:?} {:?}", r.records(), r.stored())] };
    for (i, k) in ["RESERVED", "CLOSED", "ROOTS"].into_iter().enumerate() {
        for g in (0..80).chain(TICK..TICK + 3) { v.push(ask(Msg::new("PUBLISH x").with("kind", k).with("gen", g.to_string()))); }
        for from in 0..300 { v.push(ask(Msg::new("FEED x").with("kind", k).with("form", "LEAVES").with("from", from.to_string()))); }
        for l in leaves.iter().filter(|l| l.0 as usize == i) { v.push(ask(Msg::new("SET x").with("kind", k).with("leaves", &l.1))); }
    }
    for a in accts {
        let seq: u64 = a.get("seq").unwrap().parse().unwrap();
        for s in seq.saturating_sub(1)..seq + 3 { for n in [a.get("old").unwrap().to_string(), fr(Fr::from(7u64))] {
            let mut m = Msg::new(&a.head);
            for (k, x) in &a.f { m = m.with(k, if k == "seq" { s.to_string() } else if k == "new" { n.clone() } else { x.clone() }); }
            v.push(ask(m));
        } }
    }
    v
}
/// A merged log builds the same state as an unmerged one; compacting a second time does not change the file.
#[test]
fn a_packed_log_rebuilds_the_same_relay() {
    let _alone = ALONE.lock().unwrap_or_else(|e| e.into_inner());
    let keys: Vec<_> = (1..5).map(|i| SigningKey::from_bytes(&[i; 32])).collect();
    let p = Params { n: 4, f: 1, q: 3, cap: 8, fee: 4, seals: None, tokens: vec![], keys: keys.iter().map(|k| k.verifying_key()).collect(), genesis: Default::default() };
    let one = |seed: u64| {
        let (t, leaves, accts, passed) = random_log(seed);
        let path = std::env::temp_dir().join(format!("zkp-pack-{}-{seed}", std::process::id()));
        let open = || Mutex::new(Relay::open(0, keys[0].clone(), p.clone(), &path).unwrap());
        let read = || std::fs::read_to_string(&path).unwrap();
        let state = |r: Mutex<Relay>| { let mut v = r.lock().unwrap().digest(); v.extend(view(&r, &leaves, &accts)); v };
        let same = |a: &[String], b: &[String], why: &str| if let Some(i) = (0..a.len()).find(|i| a[*i] != b[*i]) { panic!("seed {seed}, {why}, {i}: {}\n--- {}", a[i], b[i]); };
        std::fs::write(&path, &t).unwrap();
        let first = state(open()); // the state built from the original lines
        let short = read();
        assert!(short.len() < t.len());
        assert_eq!(first[6], passed, "values of the notes passed on");
        same(&first, &state(open()), "reopening");
        assert!(short == read(), "seed {seed}: the second compaction changed the file");
        // lines arriving when half is compacted: a relay is compacted many times in its life
        let cut = t[..t.len() / 2].rfind("\n\n").unwrap() + 2;
        std::fs::write(&path, &t[..cut]).unwrap();
        drop(open());
        std::fs::write(&path, zkproto::chain::read(&path).unwrap().text + &t[cut..]).unwrap();
        for _ in 0..2 { same(&first, &state(open()), "log with additions"); }
        std::fs::remove_file(&path).unwrap();
        let _ = std::fs::remove_file(zkproto::tape::Tape::file(&path));
        (short.matches("LEAVES zkp").count(), short.matches("CLAIM zkp").count() + short.matches("ROLL zkp").count())
    };
    let seeds: u64 = std::env::var("SEEDS").map_or(16, |v| v.parse().unwrap());
    let done: Vec<_> = std::thread::scope(|s| (0..4).map(|k| { let one = &one; s.spawn(move || (1..=seeds).filter(|i| i % 4 == k).map(one).collect::<Vec<_>>()) }).collect::<Vec<_>>().into_iter().flat_map(|h| h.join().unwrap()).collect());
    assert!(done.iter().any(|x| x.0 > 0) && done.iter().any(|x| x.1 > 0));
}

/// Whatever the side file, the opened relay is the same: missing, complete, old, short, damaged, of another log, or with the log behind it.
#[test]
fn a_side_file_never_changes_the_relay() {
    let _alone = ALONE.lock().unwrap_or_else(|e| e.into_inner());
    let keys: Vec<_> = (1..5).map(|i| SigningKey::from_bytes(&[i; 32])).collect();
    let p = Params { n: 4, f: 1, q: 3, cap: 8, fee: 4, seals: None, tokens: vec![], keys: keys.iter().map(|k| k.verifying_key()).collect(), genesis: Default::default() };
    let one = |seed: u64| {
        let (t, leaves, accts, _) = random_log(seed);
        let path = std::env::temp_dir().join(format!("zkp-side-{}-{seed}", std::process::id()));
        let side = zkproto::tape::Tape::file(&path);
        // (state, number of hashes from the side file); the log is written from scratch each time
        let open = |log: &str, tape: Option<&[u8]>| {
            std::fs::write(&path, log).unwrap();
            match tape { Some(b) => std::fs::write(&side, b).unwrap(), None => { let _ = std::fs::remove_file(&side); } }
            let r = Mutex::new(Relay::open(0, keys[0].clone(), p.clone(), &path).unwrap());
            let warm = r.lock().unwrap().warm;
            let mut v = r.lock().unwrap().digest();
            v.extend(view(&r, &leaves, &accts));
            (v, warm)
        };
        let half = &t[..t[..t.len() / 2].rfind("\n\n").unwrap() + 2];
        let (whole, cold) = open(&t, None);
        let good = std::fs::read(&side).unwrap();
        let (part, _) = open(half, None);
        let old = std::fs::read(&side).unwrap();
        assert!(cold == 0 && old.len() < good.len());
        let same = |x: (Vec<String>, usize), want: &[String], warm: usize, why: &str| { assert!(x.0 == want, "seed {seed}: {why}"); assert_eq!(x.1, warm, "seed {seed}: {why}"); };
        let n = |b: &[u8]| (b.len() - 48) / 32;
        same(open(&t, Some(&good)), &whole, n(&good), "full");
        same(open(&t, Some(&old)), &whole, n(&old), "old");
        assert!(std::fs::read(&side).unwrap() == good); // what was missing has been completed
        same(open(half, Some(&good)), &part, 0, "the log is behind");
        assert!(std::fs::read(&side).unwrap() == old); // and the right one was written in its place
        for at in [3, 20, 48 + 32 * 5, good.len() / 2, good.len() - 1] { let mut b = good.clone(); b[at] ^= 1; same(open(&t, Some(&b)), &whole, 0, "damaged"); }
        same(open(&t, Some(&good[..48 + 32 * 1100])), &whole, 0, "short");
        let (other, _, _, _) = random_log(seed + 1000);
        std::fs::write(&path, &other).unwrap();
        let _ = std::fs::remove_file(&side);
        drop(Relay::open(0, keys[0].clone(), p.clone(), &path).unwrap());
        same(open(&t, Some(&std::fs::read(&side).unwrap())), &whole, 0, "another log");
        // compaction while running builds the side file too; it is valid with the compacted log
        std::fs::write(&path, half).unwrap();
        let _ = std::fs::remove_file(&side);
        let r = Mutex::new(Relay::open(0, keys[0].clone(), p.clone(), &path).unwrap());
        std::fs::remove_file(&side).unwrap();
        r.lock().unwrap().advance(20_000);
        Relay::tidy(&r).unwrap();
        let want = r.lock().unwrap().digest();
        drop(r);
        let r = Relay::open(0, keys[0].clone(), p.clone(), &path).unwrap();
        assert!(r.warm >= 1024 && r.digest() == want, "seed {seed}: compaction");
        for f in [&path, &side] { std::fs::remove_file(f).unwrap(); }
    };
    std::thread::scope(|s| for k in 0..4 { let one = &one; s.spawn(move || for i in [k + 1, k + 5] { one(i) }); });
}

/// `h` equals the library hash used by the circuits; the second half of a window has the same root as a tree built from scratch.
#[test]
fn the_fast_hash_and_shared_windows_change_nothing() {
    let _alone = ALONE.lock().unwrap_or_else(|e| e.into_inner());
    let mut z = Fr::from(12345u64);
    let mut next = || { z = zk::h_slow(99, &[z]); z };
    let edge = [Fr::from(0u64), Fr::from(1u64), -Fr::from(1u64)];
    for len in 0..=9 {
        for x in edge { let v = vec![x; len]; assert_eq!(zk::h(7, &v), zk::h_slow(7, &v), "{len}"); }
        for dom in [0, 1, 7, u64::MAX] { let v: Vec<_> = (0..len).map(|_| next()).collect(); assert_eq!(zk::h(dom, &v), zk::h_slow(dom, &v), "{len}"); }
    }
    for half in [1usize, 2, 4, 16] {
        let leaves: Vec<_> = (0..2 * half).map(|_| next()).collect();
        let (mut all, mut some) = (zk::Frontier::new(), zk::Frontier::new());
        for (i, l) in leaves.iter().enumerate() {
            if i >= half { assert_eq!((all.later_half(half).n, all.later_half(half).root()), (some.n, some.root())); some.push(*l); }
            all.push(*l);
            assert_eq!(all.root(), zk::tree(&leaves[..=i], None).0);
        }
    }
    let (v, n) = ([next(), next()], 2000);
    let time = |f: &dyn Fn(u64, &[Fr]) -> Fr| { let t = Instant::now(); for i in 0..n { std::hint::black_box(f(i, &v)); } t.elapsed() / n as u32 };
    println!("hash: library {:.1?}, direct {:.1?}", time(&zk::h_slow), time(&zk::h));
}

/// Startup and compaction need less temporary memory than twice the log file (2.6 times in v0.105).
#[test]
fn opening_needs_less_than_twice_the_log() {
    use ed25519_dalek::Signer;
    let _one = ALONE.lock().unwrap_or_else(|e| e.into_inner());
    let key = |i: u8| SigningKey::from_bytes(&[i + 1; 32]);
    let path = std::env::temp_dir().join(format!("zkp-open-{}", std::process::id()));
    let mut t = String::new();
    for i in 0..8000u64 {
        let (nf, x) = (fr(Fr::from(2 * i + 1) * Fr::from(u64::MAX)), fr(Fr::from(2 * i + 2) * Fr::from(u64::MAX)));
        let g = zkproto::client::cert(&(0..3).map(|j| (j as usize, hex(&key(j).sign(spend_stmt(&nf, &x, 15).as_bytes()).to_bytes()))).collect::<Vec<_>>());
        t += &Msg::new("CERT zkp://net/local").with("kind", "FINAL").with("nf", nf).with("x", x).with("zone", "15").with("cert", g).encode();
    }
    std::fs::write(&path, &t).unwrap();
    let size = std::mem::take(&mut t).len();
    // in a network with joint signatures payment certificates are not kept in a list: all shrink
    let at: Vec<_> = (0..4).map(|i| format!("{}@127.0.0.1:{}", zkproto::attest::card(&key(i)), i + 1)).collect();
    let p = zkproto::cash::Cash::parse(&zkproto::cash::Cash::text(1, 1, &at, &[]).unwrap()).unwrap().net.p;
    let was = LIVE.load(Relaxed);
    TOP.store(was, Relaxed);
    let r = Relay::open(0, key(0), p, &path).unwrap();
    let top = TOP.load(Relaxed) - was;
    drop(r);
    let short = std::fs::metadata(&path).unwrap().len() as usize;
    for f in [path.clone(), zkproto::tape::Tape::file(&path)] { let _ = std::fs::remove_file(f); }
    assert!(short < size / 5 && top < 2 * size, "{size} -> {short}, memory {top}");
}
