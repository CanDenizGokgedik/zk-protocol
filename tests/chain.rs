//! The hash chain of a relay's log: every corrupted byte is caught, half writes and old files open.
use ark_bn254::Fr;
use ark_ff::UniformRand;
use ed25519_dalek::{Signer, SigningKey};
use std::{collections::HashMap, path::PathBuf, sync::{Arc, Mutex}};
use zkproto::{attest::{self, Ring, Seals}, chain::{self, Chain}, client::*, relay::*, wire::*, zk};

struct Tmp(PathBuf);
impl Tmp { fn new(n: &str) -> Tmp { Tmp(std::env::temp_dir().join(format!("zkp-chain-{n}-{}", std::process::id()))) } }
impl Drop for Tmp { fn drop(&mut self) { for x in ["", ".tape"] { let _ = std::fs::remove_file(format!("{}{x}", self.0.display())); } let _ = std::fs::remove_file(self.0.with_extension("tmp")); } }
fn keys() -> Vec<SigningKey> { (0..4u8).map(|i| SigningKey::from_bytes(&[i + 1; 32])).collect() }
fn open(t: &Tmp) -> std::io::Result<Relay> { open_as(t, None) }
/// In a network without lists certificates shrink to one line in compaction.
fn open_short(t: &Tmp) -> std::io::Result<Relay> {
    open_as(t, Some(Arc::new(Seals::only(Ring::new(keys().iter().map(|k| attest::Key::of(k).a).collect(), 2).unwrap()))))
}
fn open_as(t: &Tmp, seals: Option<Arc<Seals>>) -> std::io::Result<Relay> {
    Relay::open(0, keys()[0].clone(), Params { n: 4, f: 1, q: 3, cap: 1 << zk::DEPTH, fee: 4, seals, tokens: vec![], keys: keys().iter().map(|k| k.verifying_key()).collect(), genesis: HashMap::new() }, &t.0)
}
/// A different, valid result certificate
fn fin() -> Msg {
    let r = || fr(Fr::rand(&mut rand::rngs::OsRng));
    let (nf, x) = (r(), r());
    let c = cert(&(0..3).map(|j| (j, hex(&keys()[j].sign(spend_stmt(&nf, &x, 15).as_bytes()).to_bytes()))).collect::<Vec<_>>());
    Msg::new("CERT zkp://net/pool").with("kind", "FINAL").with("nf", nf).with("x", x).with("zone", "15").with("cert", c)
}
fn add(r: &Mutex<Relay>, n: usize) { for _ in 0..n { assert_eq!(Relay::serve(r, &fin()).head, "200 OK"); } }
fn records(b: &[u8]) -> Vec<String> { std::str::from_utf8(b).unwrap().split_inclusive("\n\n").map(String::from).collect() }

#[test]
fn every_damaged_byte_is_noticed() {
    let t = Tmp::new("byte");
    add(&Mutex::new(open(&t).unwrap()), 3);
    let whole = std::fs::read(&t.0).unwrap();
    let text = chain::read(&t.0).unwrap().text;
    assert!(!text.contains('#') && records(text.as_bytes()).len() == 3);
    for i in 0..whole.len() {
        for x in [1, 0x20, 0x80] {
            let mut b = whole.clone();
            b[i] ^= x;
            std::fs::write(&t.0, &b).unwrap();
            assert!(chain::read(&t.0).is_err(), "{i} {x}");
        }
    }
    let mut now = whole.clone();
    now[whole.len() / 2] ^= 1;
    std::fs::write(&t.0, &now).unwrap();
    let e = open(&t).err().unwrap().to_string();
    assert!(e.contains("record 2") && e.contains(&*t.0.to_string_lossy()), "{e}");
    assert_eq!(std::fs::read(&t.0).unwrap(), now); // the damaged file is not touched
    // deleting, inserting and moving complete records
    let r = records(&whole);
    for v in [vec![1, 2], vec![0, 2], vec![0, 0, 1, 2], vec![1, 0, 2], vec![0, 1, 2, 2]] {
        std::fs::write(&t.0, v.iter().map(|i| &*r[*i]).collect::<String>()).unwrap();
        assert!(open(&t).is_err(), "{v:?}");
    }
}

/// The file can be cut at any length: the relay opens, complete records stay, and with what is written later the file is valid again.
#[test]
fn a_file_cut_anywhere_opens_with_its_whole_records() {
    let t = Tmp::new("cut");
    add(&Mutex::new(open(&t).unwrap()), 2);
    let whole = std::fs::read(&t.0).unwrap();
    let first = records(&whole)[0].len();
    for n in 0..=whole.len() {
        std::fs::write(&t.0, &whole[..n]).unwrap();
        let k = (n + 2 >= first) as usize + (n + 2 >= whole.len()) as usize; // a record with a complete hash is complete
        let r = chain::read(&t.0).unwrap();
        assert_eq!(records(r.text.as_bytes()).len(), k, "{n}");
        if n % 97 != 0 && n + 3 < whole.len() && n.abs_diff(first) > 3 { continue; }
        let r = Mutex::new(open(&t).unwrap());
        assert_eq!(std::fs::read(&t.0).unwrap(), whole[..[0, first, whole.len()][k]]);
        add(&r, 1);
        drop(r);
        assert_eq!(records(chain::read(&t.0).unwrap().text.as_bytes()).len(), k + 1);
        open(&t).unwrap();
    }
}

/// The file without hashes of v0.96 and earlier opens; the first new record binds the old ones too.
#[test]
fn old_files_open_and_become_protected() {
    let t = Tmp::new("old");
    let old = [fin(), fin()].map(|m| m.encode()).concat();
    std::fs::write(&t.0, &old).unwrap();
    let r = Mutex::new(open(&t).unwrap());
    add(&r, 1);
    drop(r);
    open(&t).unwrap();
    let b = std::fs::read(&t.0).unwrap();
    let mut bad = b.clone();
    let i = String::from_utf8(b.clone()).unwrap().find("nf: ").unwrap() + 4;
    bad[i] = if bad[i] == b'1' { b'2' } else { b'1' };
    std::fs::write(&t.0, bad).unwrap();
    assert!(open(&t).is_err());
    std::fs::write(&t.0, [&b[..], fin().encode().as_bytes()].concat()).unwrap(); // after a hashed record no unhashed record is accepted
    assert!(open(&t).is_err());
}

/// Compaction while running rebuilds the chain; if the file was damaged meanwhile, compaction does not make it valid.
#[test]
fn tidying_keeps_the_chain_and_refuses_a_damaged_file() {
    let t = Tmp::new("compact");
    let r = Mutex::new(open(&t).unwrap());
    add(&r, 5);
    std::thread::scope(|s| {
        let h = s.spawn(|| add(&r, 60));
        for e in 1..6 { r.lock().unwrap().advance(e); Relay::tidy(&r).unwrap(); }
        h.join().unwrap();
    });
    chain::read(&t.0).unwrap();
    add(&r, 2);
    let b = std::fs::read(&t.0).unwrap();
    let n = b.len() - 200;
    let mut bad = b.clone();
    bad[n] ^= 1;
    std::fs::write(&t.0, &bad).unwrap();
    assert!(Relay::tidy(&r).is_err());
    assert_eq!(std::fs::read(&t.0).unwrap(), bad);
    // a valid file shorter than what was written is not accepted either
    let v = records(&b);
    std::fs::write(&t.0, v[..v.len() - 1].concat()).unwrap();
    assert!(Relay::tidy(&r).is_err());
    std::fs::write(&t.0, &b).unwrap();
    drop(r);
    open(&t).unwrap();
}

/// When the file is shortened, at startup or while running, later records join the new chain.
#[test]
fn a_shortened_file_goes_on_with_its_new_chain() {
    let t = Tmp::new("short");
    let size = || std::fs::metadata(&t.0).unwrap().len();
    let r = Mutex::new(open_short(&t).unwrap());
    add(&r, 20);
    let (old, new, _) = Relay::tidy(&r).unwrap();
    assert!(new < old / 2, "{old} {new}");
    add(&r, 20);
    chain::read(&t.0).unwrap();
    drop(r);
    let was = size();
    let r = Mutex::new(open_short(&t).unwrap());
    assert!(size() < was / 2);
    add(&r, 3);
    chain::read(&t.0).unwrap();
    drop(r);
    open_short(&t).unwrap();
}

#[test]
fn a_chain_depends_on_everything_before_it() {
    let seal = |v: &[&str]| { let (mut c, mut o) = (Chain::default(), String::new()); for x in v { c.seal(x, &mut o); } (c, o) };
    let (a, b) = (seal(&["A\nk: 1\n\n", "B\n\n"]), seal(&["A\nk: 1\n\nB\n\n"]));
    assert_eq!(a, b); // writing in bulk and one by one are the same
    let mut c = Chain::default();
    assert_eq!(c.open(a.1.clone().into()).unwrap(), "A\nk: 1\n\nB\n\n");
    assert_eq!(c, a.0);
    let last = |s: &str| records(s.as_bytes()).last().unwrap().clone();
    assert_ne!(last(&a.1), last(&seal(&["A\nk: 2\n\nB\n\n"]).1));
}

/// Line log: an old file is converted, every changed byte is caught, the number never decreases.
#[test]
fn a_line_log_is_converted_checked_and_never_forgets_its_number() {
    use zkproto::chain::{Book, NONE};
    let d = std::env::temp_dir().join(format!("zkp-lines-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir(&d).unwrap();
    let f = d.join("k");
    let lines = |t: &str| t.lines().filter(|l| !l.is_empty()).map(String::from).collect::<Vec<_>>();
    // an old file without hashes, its end unfinished
    std::fs::write(&f, "a 1\nb 2\nc").unwrap();
    std::fs::set_permissions(&f, std::os::unix::fs::PermissionsExt::from_mode(0o600)).unwrap();
    let (mut b, t) = Book::open(&f).unwrap();
    assert_eq!((lines(&t), b.count()), (vec!["a 1".to_string(), "b 2".into()], 2));
    b.add("c 3\nd 4\n").unwrap(); // a single record of two lines
    assert_eq!(b.count(), 3);
    drop(b);
    let whole = std::fs::read(&f).unwrap();
    assert_eq!(std::os::unix::fs::PermissionsExt::mode(&std::fs::metadata(&f).unwrap().permissions()) & 0o777, 0o600); // the converted file is not opened up to others
    let (b, t) = Book::open(&f).unwrap();
    assert_eq!((lines(&t).len(), b.count()), (4, 3));
    drop(b);
    assert_eq!(std::fs::read(&f).unwrap(), whole);
    // whichever byte is damaged, except in the ending of the last record, the file does not open and is not touched
    for i in 0..whole.len() - 2 {
        let mut x = whole.clone();
        x[i] ^= 1;
        std::fs::write(&f, &x).unwrap();
        assert!(Book::open(&f).is_err(), "{i}");
        assert_eq!(std::fs::read(&f).unwrap(), x);
    }
    // a half write is dropped and the next record does not stick to it
    std::fs::write(&f, [&whole[..], b"e 5\n#12"].concat()).unwrap();
    let (mut b, _) = Book::open(&f).unwrap();
    b.add("e 5\n").unwrap();
    // nothing is written after a line someone else added
    let good = std::fs::read(&f).unwrap();
    std::fs::write(&f, [&good[..], b"x\n"].concat()).unwrap();
    assert!(b.add("f 6\n").is_err());
    std::fs::write(&f, &good).unwrap();
    b.add("f 6\n").unwrap();
    assert_eq!(b.count(), 5);
    // compaction keeps the number even if all records are deleted
    b.rewrite(&["e 5\n".into()]).unwrap();
    assert_eq!((b.count(), Book::open(&f).unwrap().0.count()), (5, 5));
    b.rewrite(&[]).unwrap();
    b.rewrite(&[]).unwrap();
    let (mut b, t) = Book::open(&f).unwrap();
    assert_eq!((lines(&t), b.count()), (vec![NONE.to_string()], 5));
    b.add("g 7\n").unwrap();
    assert_eq!(Book::open(&f).unwrap().0.count(), 6);
    // two-step compaction: a record added in between goes to both the old and the new file
    let (mut b, _) = Book::open(&f).unwrap();
    let old = std::fs::read(&f).unwrap();
    b.begin(&["g 7\n".into()]).unwrap();
    b.add("h 8\n").unwrap();
    assert!(std::fs::read(&f).unwrap().starts_with(&old));
    let half = d.join("midway"); // a process dying here reopens with the old file and all records
    std::fs::copy(&f, &half).unwrap();
    let (h, t) = Book::open(&half).unwrap();
    assert!(lines(&t).ends_with(&["g 7".into(), "h 8".into()]) && h.count() == 7);
    b.finish().unwrap();
    b.add("i 9\n").unwrap();
    assert!(b.finish().is_err());
    let (b, t) = Book::open(&f).unwrap();
    assert_eq!((lines(&t), b.count()), (vec!["g 7".to_string(), "h 8".into(), "i 9".into()], 8));
    // a file never written stays empty
    let e = d.join("empty");
    Book::open(&e).unwrap().0.rewrite(&[]).unwrap();
    assert_eq!((std::fs::metadata(&e).unwrap().len(), Book::open(&e).unwrap().0.count()), (0, 0));
    let _ = std::fs::remove_dir_all(&d);
}
