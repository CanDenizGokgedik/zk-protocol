//! Input from strangers: whatever arrives, nothing may panic, and no claimed length may turn into memory.
//! A panic in a relay is worse than it looks. If it happens under the relay's lock, every later request fails too: one message would stop the relay.
use ark_bn254::Fr;
use ed25519_dalek::SigningKey;
use rand::{rngs::StdRng, Rng, SeedableRng};
use sha2::{Digest, Sha256};
use std::{alloc::*, collections::HashMap, io::{Read, Write}, net::{TcpListener, TcpStream}, panic::{catch_unwind, AssertUnwindSafe}, sync::{atomic::{AtomicUsize, Ordering::Relaxed}, mpsc, Arc, Mutex}};
use zkproto::{attest, client::{Client, Net}, gateway::Gateway, ballot::{Permit, Vote}, lang::{self, Lang, Note, Sent}, letter::Request, list::List, node::{Job, Network}, relay::*, run, seal::Part, web::{visit, Ban, Card, Fetch, Need, Shown, Url, Wallet}, wire::*};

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

struct Mem(Vec<Mutex<Relay>>);
impl Net for Mem { fn call(&self, i: usize, m: &Msg) -> Option<Msg> { Some(Relay::serve(&self.0[i], m)) } }
/// Relays that change their honest answers. `who`: the ones that lie.
struct Liars<'a> { net: &'a Mem, who: u64, rng: Mutex<StdRng>, bad: Vec<String> }
impl Net for Liars<'_> {
    fn call(&self, i: usize, m: &Msg) -> Option<Msg> {
        let mut a = self.net.call(i, m)?;
        let mut r = self.rng.lock().unwrap();
        if self.who >> i & 1 == 0 || r.gen_bool(0.3) { return Some(a); }
        if r.gen_bool(0.1) { return None; }
        if r.gen_bool(0.1) { a.head = ["", "200 OK", "200 ACK", "412 UNKNOWN_ROOT", "412 UNKNOWN_BASE", "404 EMPTY_LIST", "410 GONE 18446744073709551615", "503 BUSY", "503 BUSY é", "409 é"][r.gen_range(0..10)].into(); }
        for _ in 0..r.gen_range(1..3) {
            let k: Vec<String> = a.f.keys().cloned().collect();
            if k.is_empty() { break; }
            let k = &k[r.gen_range(0..k.len())];
            match r.gen_range(0..4) {
                0 => { a.f.remove(k); }
                1 => { let v = a.f[k].clone(); if !v.is_empty() { let v = String::from_utf8_lossy(&spoil(v.as_bytes(), &mut r)).replace('\n', ""); a = a.with(k, v); } }
                _ => a = a.with(k, &self.bad[r.gen_range(0..self.bad.len())]),
            }
        }
        Some(a)
    }
}
/// A client asks relays that lie about everything, and receives altered payment certificates. It may fail, but not stop, and no altered certificate pays.
#[test]
fn lying_relays_and_payers_cannot_stop_a_client() {
    let _alone = ALONE.lock().unwrap_or_else(|e| e.into_inner());
    let client = || { let mut c = Client::new(100); c.linger = std::time::Duration::ZERO; c };
    let (mut a, mut b) = (client(), client());
    let p = Params { genesis: [&a, &b].map(|c| (c.acct(), c.commitment())).into(), ..params() };
    let net = Mem((0..4).map(|i| Mutex::new(Relay::new(i, key(i as u8 + 1), p.clone()))).collect());
    let set = [a.reserve(&net, &p, p.all()).unwrap(), b.reserve(&net, &p, p.all()).unwrap()];
    let bill = b.invoice();
    let slip = a.pay(&net, &p, 0, 0, &bill, 1, &set, &mut || ()).unwrap();
    let (bad, mut rng) = (nasty(), StdRng::seed_from_u64(5));
    let (mut died, mut fine) = (vec![], 0);
    for f in slip.f.keys() {
        for v in &bad {
            let m = slip.clone().with(f, v);
            let mut c = b.clone();
            match catch_unwind(AssertUnwindSafe(|| c.accept(&net, &p, &m))) { Ok(Ok(n)) => assert_eq!(n, 1, "{f}: {v}"), Ok(Err(_)) => (), Err(_) => died.push(format!("accept {f}: {v}")) }
        }
    }
    for k in 0..80u64 {
        let liars = Liars { net: &net, who: if k % 2 == 0 { 15 } else { 1 << (k / 2 % 4) }, rng: Mutex::new(StdRng::seed_from_u64(k)), bad: bad.clone() };
        let (mut c, kind) = (b.clone(), [RESERVED, CLOSED, ROOTS][rng.gen_range(0..3)]);
        let r = catch_unwind(AssertUnwindSafe(|| [c.sync(&liars, &p).is_ok(), c.shared_set(&liars, &p, kind, &[]).is_ok(), c.set_from(&liars, &p, 0, kind).is_ok(), c.accept(&liars, &p, &slip).is_ok()]));
        match r { Ok(x) => { fine += x.iter().filter(|x| **x).count(); assert!(x[3]); } Err(_) => died.push(format!("round {k}")) }
    }
    assert!(died.is_empty(), "{died:?}");
    assert!(fine > 80, "the lies were so crude that nothing got past the first check: {fine}");
    // account steps are proven, so only a few: one liar changes nothing, four get nowhere, and afterwards the same step still completes
    for (k, who) in [(1, 1), (2, 15), (3, 15)] {
        let liars = Liars { net: &net, who, rng: Mutex::new(StdRng::seed_from_u64(k)), bad: bad.clone() };
        let r = catch_unwind(AssertUnwindSafe(|| b.reserve(&liars, &p, p.all()).is_ok())).expect("a step panicked");
        if who == 1 { assert!(r); }
        b.resume(&net, &p).unwrap();
    }
}

/// A site that completes the handshake and then says whatever it is told to. Written from the protocol description, not with the library's own code.
struct EvilSite { url: String, say: mpsc::Sender<Vec<Vec<u8>>> }
fn evil_site() -> EvilSite {
    use chacha20poly1305::{aead::{Aead, KeyInit, Payload}, ChaCha20Poly1305};
    use x25519_dalek::{PublicKey, StaticSecret};
    fn hash(v: &[&[u8]]) -> [u8; 32] { let mut h = Sha256::new(); for p in v { h.update((p.len() as u64).to_be_bytes()); h.update(p); } h.finalize().into() }
    let recv = |mut s: &TcpStream| { let mut n = [0; 4]; s.read_exact(&mut n).ok()?; let mut b = vec![0; u32::from_be_bytes(n) as usize]; s.read_exact(&mut b).ok()?; Some(b) };
    let (l, k) = (TcpListener::bind("127.0.0.1:0").unwrap(), StaticSecret::from([8; 32]));
    let id = PublicKey::from(&k).to_bytes();
    let url = format!("zkp://{}@{}/x.html", hex(&id), l.local_addr().unwrap());
    let (say, todo) = mpsc::channel::<Vec<Vec<u8>>>();
    std::thread::spawn(move || for s in l.incoming().flatten() {
        let Ok(answers) = todo.recv() else { return };
        let _ = (|| {
            let hello = recv(&s)?;
            let e: [u8; 32] = hello[..32].try_into().ok()?;
            let h1 = hash(&[b"zkp-web-v0", &id, &e]);
            let f = StaticSecret::from([7; 32]);
            let fp = PublicKey::from(&f).to_bytes();
            let h2 = hash(&[&h1, &hello[32..], &fp]);
            let mut key = [0; 32];
            let dh = [k.diffie_hellman(&e.into()).to_bytes(), f.diffie_hellman(&e.into()).to_bytes()].concat();
            hkdf::Hkdf::<Sha256>::new(Some(&h2), &dh).expand(b"zkp-web-v0|site", &mut key).ok()?;
            let c = ChaCha20Poly1305::new(&key.into());
            for (i, msg) in answers.iter().enumerate() {
                let mut n = [0; 12];
                n[4..].copy_from_slice(&(i as u64 + 1).to_be_bytes());
                let b = c.encrypt(&n.into(), Payload { msg, aad: &h2 }).ok()?;
                let b = if i == 0 { [&fp[..], &b].concat() } else { recv(&s)?; b };
                (&s).write_all(&[&(b.len() as u32).to_be_bytes()[..], &b].concat()).ok()?;
            }
            Some(())
        })();
    });
    EvilSite { url, say }
}
/// Agrees to everything: the worst case for the code behind the consent screen.
struct Yes(Card);
impl Wallet for Yes { fn prove(&self, u: &Url, n: &Need, a: Fr, k: Fetch) -> Result<Shown, String> { zkproto::web::describe(n); Card { allow: Some(n.id()), ..self.0.clone() }.prove(u, n, a, k) } }

/// Conditions, lists, ban lists and keys from a malicious site, to the wallet and to the browser bridge.
#[test]
fn a_lying_site_cannot_stop_a_visitor() {
    let _alone = ALONE.lock().unwrap_or_else(|e| e.into_inner());
    let list = List::sign(&[3; 32], 1, [5, 6].map(|k| lang::card(lang::id(Fr::from(k as u64)), &[1990])).into());
    let card = Card { sk: 5u64.into(), facts: vec![("born".into(), 1990)], list: Some(list.clone()), typed: HashMap::from([("k#0".into(), 1), ("k#1".into(), 2), ("k#2".into(), 3)]), allow: None, hits: None, turns: None };
    let progs = [lang::AGE, lang::MEMBER, "public p[3]\nassert pick(p, me - me + 1) == p[1] and sum(p) == p[1] + p[2] + p[3]\noutput y = p[2]", "input k[3] \"Three\"\npublic w[40]\nfor i in 1..3: assert k[i] <= w[i] or div(k[i], k[1]) >= 0\noutput z = k[2]",
        "secret born\npublic a\nlist members\nmember card(id(me), born)\nunbanned\nassert min(a, 3) <= mod(7, 4)\nmark me"];
    let good = |t: &str| {
        let l = Lang::parse(t).unwrap();
        let m = Msg::new("401 PROVE").with("program", hex(l.text.as_bytes())).with("public", frs(&vec![Fr::from(2008u64); l.publics.len()])).with("once", "no");
        let m = if l.unbanned { m.with("bans", hex(format!("ever {} /a\n", some(4)).as_bytes())) } else { m };
        (m, if l.list { list.bytes() } else { vec![] }, lang::pack(&lang::keys(&lang::setup(&l).unwrap()).unwrap()).unwrap())
    };
    let goods: Vec<_> = progs.iter().map(|t| good(t)).collect();
    let site = evil_site();
    let url = Url::parse(&site.url).unwrap();
    let page = |m: &Msg, b: &[u8]| [m.encode().as_bytes(), b].concat();
    let ok = Msg::new("200 OK");
    let yes = Yes(card.clone());
    for (m, b, k) in &goods { // untouched answers go all the way: the site above speaks the real protocol
        site.say.send(vec![page(m, b), page(&Msg::new("200 KEYS"), k), page(&ok, b"hi")]).unwrap();
        assert_eq!(visit(&url, &yes).unwrap().1, b"hi", "{m:?}");
    }
    let door = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = door.local_addr().unwrap().port();
    let bridge = Arc::new(Gateway::new(Some(card), port));
    let home = bridge.home();
    std::thread::spawn(move || bridge.serve(door));
    let (bad, mut rng) = (nasty(), StdRng::seed_from_u64(21));
    let mut died = vec![];
    for n in 0..300 {
        let (m, b, k) = &goods[rng.gen_range(0..goods.len())];
        let (mut m, mut b, mut k) = (m.clone(), b.clone(), k.clone());
        for _ in 0..rng.gen_range(1..3) {
            match rng.gen_range(0..8) {
                0 => { let t = unhex(m.get("program").unwrap_or("")).unwrap_or_default(); if !t.is_empty() { m = m.with("program", hex(&spoil(&t, &mut rng))); } }
                1 => m = m.with("public", ["", &some(1), &vec![some(7); 3].join(","), &vec![some(7); 41].join(",")][rng.gen_range(0..4)]),
                2 => m = m.with("once", ["ever", "0", "18446744073709551615", "-", ""][rng.gen_range(0..5)]),
                3 => m = m.with("bans", hex(format!("{} {} /a\n", ["no", "ever", "18446744073709551615"][rng.gen_range(0..3)], bad[rng.gen_range(0..bad.len())]).repeat(rng.gen_range(0..80)).as_bytes())),
                4 => { let f = ["program", "public", "once", "bans"][rng.gen_range(0..4)]; m = m.with(f, &bad[rng.gen_range(0..bad.len())]); }
                5 => m.head = ["200 OK", "301 MOVED", "401 PROVE", "", "500 é"][rng.gen_range(0..5)].into(),
                6 => if !b.is_empty() { b = spoil(&b, &mut rng) },
                _ => k = spoil(&k, &mut rng),
            }
        }
        if rng.gen_bool(0.05) { m = m.with("path", &bad[rng.gen_range(0..bad.len())]); }
        let answers = vec![page(&m, &b), page(&Msg::new("200 KEYS"), &k), page(&ok, b"hi")];
        site.say.send(answers.clone()).unwrap();
        if n % 3 > 0 {
            if catch_unwind(AssertUnwindSafe(|| visit(&url, &yes))).is_err() { died.push(format!("wallet: {m:?}")); }
        } else { // a thread of the bridge that panics closes the connection without an answer
            let mut s = TcpStream::connect(("127.0.0.1", port)).unwrap();
            let to = home.strip_prefix(&format!("http://127.0.0.1:{port}")).unwrap();
            write!(s, "GET {to}{} HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n\r\n", &site.url[6..]).unwrap();
            let mut t = vec![];
            let _ = s.read_to_end(&mut t);
            if !t.starts_with(b"HTTP/1.1 ") { died.push(format!("bridge: {m:?}")); }
        }
    }
    assert!(died.is_empty(), "{} visits panicked; the first: {}", died.len(), died[0]);
}
