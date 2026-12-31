//! Input from strangers: whatever arrives, nothing may panic, and no claimed length may turn into memory.
//! A panic in a relay is worse than it looks. If it happens under the relay's lock, every later request fails too: one message would stop the relay.
use ark_bn254::Fr;
use ed25519_dalek::SigningKey;
use rand::{rngs::StdRng, Rng, SeedableRng};
use std::{alloc::*, collections::HashMap, panic::{catch_unwind, AssertUnwindSafe}, sync::{atomic::{AtomicUsize, Ordering::Relaxed}, Mutex}};
use zkproto::{attest, ballot::{Permit, Vote}, lang::{self, Lang, Note, Sent}, letter::Request, list::List, node::{Job, Network}, relay::*, run, seal::Part, web::{Ban, Url}, wire::*};

/// Remembers the largest single allocation.
struct Largest;
static TOP: AtomicUsize = AtomicUsize::new(0);
unsafe impl GlobalAlloc for Largest {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 { TOP.fetch_max(l.size(), Relaxed); System.alloc(l) }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) { System.dealloc(p, l) }
}
#[global_allocator]
static A: Largest = Largest;
/// The allocator counts the whole process: tests run one after another.
static ALONE: Mutex<()> = Mutex::new(());

fn key(i: u8) -> SigningKey { SigningKey::from_bytes(&[i; 32]) }
fn some(n: u64) -> String { fr(Fr::from(n)) }
fn params() -> Params { Params { n: 4, f: 1, q: 3, cap: 256, fee: 4, seals: None, tokens: vec![], keys: (1..5).map(|i| key(i).verifying_key()).collect(), genesis: HashMap::from([(some(1), some(2))]) } }
/// Values that break careless code: ends of the number types, other spellings, wrong lengths, non-ASCII text.
fn nasty() -> Vec<String> {
    let mut v: Vec<String> = [0, 1, 63, 64, 65, 1 << 15, (1 << 39) - 1, 1 << 39, (1 << 39) + 1, 1 << 40, 1 << 63, u64::MAX - 72, u64::MAX - 8, u64::MAX - 1, u64::MAX].map(|n: u64| n.to_string()).into();
    v.extend(["", "-1", "+1", "007", "18446744073709551616", ",", ",,", ";", "=", "-", "0=", "64=00", "18446744073709551615=00", "00", "0", "zz", "é", "ééééééééééééééééééééééééééééééééé", "pay|", "pay|é"].map(String::from));
    v.extend([some(0), some(1), "ff".repeat(32), "00".repeat(31), "00".repeat(33), "00".repeat(128), vec![some(1); 8].join(","), (0..8).map(some).collect::<Vec<_>>().join(","), vec![some(5); 300].join(",")]);
    v.push(format!("{},{},{}", u64::MAX, "00".repeat(32), "00".repeat(32))); // a token of the last possible epoch
    v
}

/// Up to v0.110 this one message, which needs no account and no proof, stopped a relay built without `--release` until it was restarted.
#[test]
fn a_spend_from_the_end_of_time_is_only_refused() {
    let _alone = ALONE.lock().unwrap_or_else(|e| e.into_inner());
    let r = Mutex::new(Relay::new(0, key(1), params()));
    let m = Msg::new("SPEND zkp://net/x").with("nf", some(1)).with("vc", some(1)).with("event", "tea").with("zone", "15").with("now", u64::MAX.to_string());
    let a = catch_unwind(AssertUnwindSafe(|| Relay::serve(&r, &m).head));
    assert!(!r.is_poisoned(), "every later request would fail");
    assert_eq!(a.unwrap(), "425 FUTURE_EPOCH 0");
}

/// Every command with every field in every bad form, then random mixtures. The relay answers all of them and still works afterwards.
#[test]
fn no_message_stops_a_relay() {
    let _alone = ALONE.lock().unwrap_or_else(|e| e.into_inner());
    let vk = "00".repeat(32 + 3 * 64 + 8 + 32 * 4);
    let run = format!("RUN zkp://net/{}", run::id(&unhex(&vk).unwrap()));
    let eight = (0..8).map(some).collect::<Vec<_>>().join(",");
    let one = some(1);
    let base: Vec<(&str, &str)> = vec![("nf", &one), ("vc", &one), ("event", "tea"), ("zone", "15"), ("now", "100"), ("acc", &one), ("rcom", &one), ("com", &one), ("key", &one), ("evsig", "00"), ("z", &eight),
        ("proof", "00"), ("fresh", "00"), ("rfresh", "00"), ("acct", &one), ("old", "00"), ("new", &one), ("r", &one), ("seq", "1"), ("sigma", &one), ("mode", "BATCH"), ("kind", "RESERVED"), ("list", "CLOSED"), ("pub", "0"),
        ("gen", "0"), ("count", "1"), ("root", &one), ("pubsig", "00"), ("cert", "0=00"), ("leaf", &one), ("leaves", &one), ("from", "0"), ("form", "LEAVES"), ("x", &one), ("l1", &one), ("l2", &one), ("split", "00"),
        ("vk", &vk), ("until", "101"), ("nul", &one), ("data", &one), ("who", "3"), ("id", "00"), ("tperiod", "100"), ("tblind", "00")];
    let heads = ["DESCRIBE", "CERT", "SET", "PUBLISH", "FEED", "HEAD", "EPOCH", "TICK", "DONE", "OLD", "LEAVES", "SPEND", "BURN", "PASS", "PASSED", "RAN", "ROLL", "CLAIM", "NONCE", "SEAL", ""].map(|v| format!("{v} zkp://net/x"));
    let msg = |h: &str| base.iter().fold(Msg::new(h), |m, (k, v)| m.with(k, *v));
    let bad = nasty();
    let mut all = vec![];
    for h in heads.iter().chain([&run]) {
        let kinds: &[&str] = if h.starts_with("CERT") { &["FINAL", "PAID", "HEAD", "CLAIM", "BATCH", "ROLL"] } else { &["RESERVED", "ROOTS"] };
        for k in kinds {
            let m = msg(h).with("kind", *k);
            for (f, _) in base.iter().chain(&[("pass", ""), ("work", ""), ("once", ""), ("own", ""), ("fee", ""), ("base", "")]) {
                let mut gone = m.clone();
                gone.f.remove(*f);
                all.push(gone);
                all.extend(bad.iter().map(|v| m.clone().with(f, v)));
            }
        }
    }
    let mut rng = StdRng::seed_from_u64(7);
    for _ in 0..20_000 {
        let mut m = msg(if rng.gen_bool(0.1) { &run } else { &heads[rng.gen_range(0..heads.len())] });
        for _ in 0..rng.gen_range(2..6) { m = m.with(base[rng.gen_range(0..base.len())].0, &bad[rng.gen_range(0..bad.len())]); }
        all.push(m);
    }
    let r = Mutex::new(Relay::new(0, key(1), params()));
    r.lock().unwrap().advance(100);
    let mut died = vec![];
    for m in &all {
        if catch_unwind(AssertUnwindSafe(|| Relay::serve(&r, m))).is_err() { died.push(m.encode()); r.clear_poison(); }
    }
    assert!(died.is_empty(), "{} of {} messages made the relay panic; the first:\n{}", died.len(), all.len(), died[0]);
    assert!(Relay::serve(&r, &Msg::new("DESCRIBE zkp://net/")).head == "200 OK");
}

/// One change of the kind an attacker would make.
fn spoil(b: &[u8], r: &mut StdRng) -> Vec<u8> {
    let mut b = b.to_vec();
    let at = r.gen_range(0..b.len());
    match r.gen_range(0..7) {
        0 => b[at] ^= 1 << r.gen_range(0..8),
        1 => b.truncate(at),
        2 => { let n = r.gen_range(1..9).min(b.len() - at); b[at..at + n].fill(0xff); } // a length field at its largest
        3 => { let n = r.gen_range(1..9).min(b.len() - at); b[at..at + n].fill(0); }
        4 => { let n = r.gen_range(1..40).min(b.len() - at); let c = b[at..at + n].to_vec(); b.splice(at..at, c); }
        5 => { let v = nasty(); b.splice(at..at, v[r.gen_range(0..v.len())].bytes()); }
        _ => { let n = r.gen_range(1..40).min(b.len() - at); b.drain(at..at + n); }
    }
    b
}

/// Every reader of foreign bytes, fed with damaged copies of something valid.
#[test]
fn no_file_or_text_breaks_a_reader() {
    let _alone = ALONE.lock().unwrap_or_else(|e| e.into_inner());
    let src = "public p[3]\nsecret born\nlist members\nmember card(id(me), born)\ndef twice(x) = x + x\nfor i in 1..3: assert p[i] < twice(9)\nassert pick(p, 1) <= max(born, 'a')\noutput y = p[1] # said aloud\nmark me";
    assert!(Lang::parse(src).is_ok());
    // a small key: a valid copy of a large one takes long to decode, and the reader is the same
    let l = Lang::parse("public p[3]\nsecret a\nassert a == p[1] * p[2]\noutput y = p[3]\nmark 5").unwrap();
    let raw = lang::setup(&l).unwrap();
    let packed = lang::pack(&lang::keys(&raw).unwrap()).unwrap();
    let vk = lang::vk(&lang::keys(&raw).unwrap());
    let n = lang::public(&l, 1, &[1u64.into()], &[], 1u64.into(), 1u64.into(), 1u64.into(), &[1u64.into(); 3], &[1u64.into()]);
    let list = List::sign(&[3; 32], 1, (1..6u64).map(Fr::from).collect());
    let ask = Request::new("library", "public limit\nsecret born\nassert born <= limit\nmark me", vec![2008u64.into()], None, None).unwrap().0.bytes();
    let net = Network::text(1, 0, &(1..5).map(|i| format!("{}@127.0.0.1:{i}", hex(key(i).verifying_key().as_bytes()))).collect::<Vec<_>>(), &[hex(key(9).verifying_key().as_bytes())]).unwrap();
    let vote = format!("{};{};00;00;-", some(1), some(2));
    let permit = Permit::sign("net", &key(9), "p", 3, &[1u64.into()], 5, 0).text();
    let part = format!("1;{};{}", "00".repeat(64), "00".repeat(192));
    type Reader<'a> = Box<dyn Fn(&[u8]) + 'a>;
    fn text<'a>(f: impl Fn(&str) + 'a) -> Reader<'a> { Box::new(move |b| f(&String::from_utf8_lossy(b))) }
    let readers: Vec<(&str, usize, Vec<u8>, Reader)> = vec![
        ("proving key", 150, raw.clone(), Box::new(|b| { lang::keys(b); })),
        ("packed proving key", 300, packed.clone(), Box::new(|b| { lang::keys(b); })),
        ("verifying key", 2000, vk, Box::new(|b| { run::verify(b, &n, &[0; 128]); })),
        ("request letter", 300, ask, Box::new(|b| { let _ = Request::parse(b); })),
        ("list", 3000, list.bytes(), Box::new(|b| { List::read(b); })),
        ("list file", 3000, list.text().into(), text(|s| { List::parse(s); })),
        ("program", 20_000, src.into(), text(|s| { let _ = Lang::parse(s); })),
        ("message", 5000, Msg::new("GET").with("a", "1").with("b", "2").encode().into(), Box::new(|b| { read_msg(b); })),
        ("address", 5000, format!("zkp://{}@127.0.0.1:70/a/b", "09".repeat(32)).into(), text(|s| { Url::parse(s); })),
        ("ban list", 5000, format!("ever {} /a\n20000 {} /b", some(4), some(5)).into(), text(|s| { Ban::list(s); })),
        ("network file", 5000, net.into(), text(|s| { let _ = Network::parse(s); })),
        ("vote", 5000, vote.into(), text(|s| { Vote::parse("p", 3, s); })),
        ("permit", 5000, permit.into(), text(|s| { Permit::parse(s); })),
        ("opening share", 5000, part.into(), text(|s| { Part::parse(s); })),
        ("signing card", 1000, attest::card(&key(1)).into(), text(|s| { attest::uncard(s); })),
        ("nonce", 3000, vec![some(1); 4].join(",").into(), text(|s| { attest::unpoints(s); })),
        ("note", 5000, Note { blind: 5u64.into(), exp: 9, vals: vec![1u64.into()] }.text().into(), text(|s| { Note::parse(s); })),
        ("sent note", 5000, Sent { to: 5u64.into(), exp: 9, vals: vec![1u64.into()] }.text().into(), text(|s| { Sent::parse(s); })),
    ];
    let mut rng = StdRng::seed_from_u64(11);
    for (name, times, good, read) in readers {
        let start = std::time::Instant::now();
        read(&good);
        for k in 0..times {
            let mut b = good.clone();
            for _ in 0..rng.gen_range(1..4) { if !b.is_empty() { b = spoil(&b, &mut rng); } }
            TOP.store(0, Relaxed);
            let ok = catch_unwind(AssertUnwindSafe(|| read(&b))).is_ok();
            let top = TOP.load(Relaxed);
            assert!(ok, "{name}: case {k} panicked: {:?}", String::from_utf8_lossy(&b[..b.len().min(2000)]));
            // an empty point costs one bit in a packed key and 200 bytes in memory; everything else stays near its own size
            assert!(top <= (4 << 20) + 2000 * b.len(), "{name}: case {k} of {} bytes allocated {top} bytes at once", b.len());
        }
        println!("{name}: {times} damaged copies in {:.1?}", start.elapsed());
    }
}

/// The closing week of a job comes from whoever sends the job folder.
#[test]
fn a_job_with_an_impossible_week_is_refused() {
    let _alone = ALONE.lock().unwrap_or_else(|e| e.into_inner());
    let net = Network::parse(&Network::text(1, 0, &(1..5).map(|i| format!("{}@127.0.0.1:{i}", hex(key(i).verifying_key().as_bytes()))).collect::<Vec<_>>(), &[]).unwrap()).unwrap();
    let d = std::env::temp_dir().join(format!("zkp-hostile-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    Job::open(&net, &d, "secret x\nassert x == 3\ngive x\nmark me", "job", 2, &HashMap::new(), None, None, None, None).unwrap();
    let t = std::fs::read_to_string(d.join("job.txt")).unwrap();
    let was = t.lines().find(|l| l.starts_with("until: ")).unwrap();
    assert!(Job::load(&net, &d).is_ok());
    for week in [u64::MAX, u64::MAX - 51, u64::MAX / 7, 1 << 15] {
        std::fs::write(d.join("job.txt"), t.replace(was, &format!("until: {week}"))).unwrap();
        let r = catch_unwind(AssertUnwindSafe(|| Job::load(&net, &d).is_err()));
        assert!(matches!(r, Ok(true)), "{week}: {r:?}");
    }
    std::fs::remove_dir_all(&d).unwrap();
}
