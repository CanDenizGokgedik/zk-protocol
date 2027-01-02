//! zkp:// sites: a page with a condition, interception, replay, dodging rules, and a curious site.
use ark_bn254::Fr;
use std::{collections::HashMap, io::{Read, Write}, net::{TcpListener, TcpStream}, path::{Path, PathBuf}, sync::{Arc, Mutex}};
use zkproto::{gateway::Gateway, lang::{self, AGE, MEMBER}, list::List, web::*};
type Proof = Result<Shown, String>;

const KURUM: [u8; 32] = [77; 32];
const GRID: &str = "public w[40]\ninput k[3] \"Three <numbers>\"\nfor i in 1..3: assert k[i] == w[10*i]";
const POLL: &str = "secret born\ninput choice \"Which <book>?\"\nlist members\nmember card(id(me), born)\nassert choice >= 1 and choice <= 3\noutput choice\nmark me";
fn card(sk: u64, born: u64) -> Fr { lang::card(lang::id(sk.into()), &[born]) }
fn list() -> Vec<Fr> { vec![card(5, 1990), card(6, 2015)] }
fn signed(v: u64, l: Vec<Fr>) -> List { List::sign(&KURUM, v, l) }
fn person(sk: u64, born: u64) -> Card { Card { sk: sk.into(), facts: vec![("born".into(), born)], list: Some(signed(1, list())), typed: HashMap::new(), allow: None, hits: None, turns: None } }
/// A user who agrees to membership conditions and to "born in `limit` or earlier".
struct User { card: Card, limit: u64 }
impl Wallet for User {
    fn prove(&self, u: &Url, n: &Need, a: Fr, k: Fetch) -> Proof {
        let ok = n.program.starts_with(MEMBER) || n.program == POLL || n.program == AGE && n.public == [Fr::from(self.limit)];
        Card { allow: ok.then(|| n.id()), ..self.card.clone() }.prove(u, n, a, k)
    }
}
fn wallet(sk: u64, born: u64, limit: u64) -> User { User { card: person(sk, born), limit } }
fn rule(limit: u64) -> Rule { Rule { program: AGE.into(), public: HashMap::from([("limit".into(), limit.into())]), once: Once::No } }
fn member(once: Once) -> Rule { Rule { program: MEMBER.into(), public: HashMap::new(), once } }
fn times(once: Once) -> Rule { Rule { program: format!("{MEMBER} times 3"), public: HashMap::new(), once } }
fn store() -> PathBuf { std::env::temp_dir().join(format!("zkp-web-keys-{}", std::process::id())) }
struct Host { url: String, dir: PathBuf, key: u8 }
impl Drop for Host { fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.dir); } }
impl Host {
    fn at(&self, p: &str) -> Url { Url::parse(&format!("{}{p}", self.url)).unwrap() }
    fn issuer(&self) -> PathBuf { self.dir.join(".list") }
    /// Opens the same folder and logs with a new server.
    fn start(&mut self, limit: u64) {
        let rules = HashMap::from([("/secret.txt".into(), rule(limit)), ("/member.txt".into(), member(Once::No)), ("/once.txt".into(), member(Once::Ever)), ("/day.txt".into(), Rule { once: Once::Day(0), ..rule(limit) }), ("/sub/index.html".into(), member(Once::Ever)), ("/three.txt".into(), times(Once::Day(0))), ("/trio.txt".into(), times(Once::Ever)),
            ("/vote.txt".into(), Rule { program: POLL.into(), public: HashMap::new(), once: Once::Ever }),
            ("/array.txt".into(), Rule { program: GRID.into(), public: (1..=40).map(|i| (format!("w_{i}"), Fr::from(500 + i as u64))).collect(), once: Once::No })]);
        let s = Arc::new(Site::new([self.key; 32], &self.dir, rules, Some(&self.issuer()), &store(), Some(&self.dir.join(".used"))).unwrap());
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        self.url = format!("zkp://{}@{}", s.id(), l.local_addr().unwrap());
        std::thread::spawn(move || s.serve(l));
    }
}
fn write_list(f: &Path, l: &List) { std::fs::write(f, l.text()).unwrap(); }
fn host(name: &str, key: u8, limit: u64) -> Host {
    let dir = std::env::temp_dir().join(format!("zkp-web-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let mut h = Host { url: String::new(), dir, key };
    std::fs::create_dir_all(h.dir.join("sub")).unwrap();
    write_list(&h.issuer(), &signed(1, list()));
    for (f, t) in [("open.txt", "everyone"), ("secret.txt", "SECRET-TEXT"), ("member.txt", "membersonly"), ("once.txt", "once"), ("day.txt", "daily"), ("vote.txt", "vote taken"), ("array.txt", "array ok"), ("three.txt", "article"), ("trio.txt", "trio"), ("sub/a.txt", "sub"), ("sub/index.html", "<a href=\"zkp://x\">"), (".zkp-key", "KEY")] { std::fs::write(h.dir.join(f), t).unwrap(); }
    std::os::unix::fs::symlink("/etc/hosts", h.dir.join("outside")).unwrap();
    h.start(limit);
    h
}
fn why<T>(r: std::io::Result<T>) -> String { r.err().expect("should have been refused").to_string() }

#[test]
fn a_page_opens_only_with_the_proof_it_asks_for() {
    let h = host("main", 1, 2008);
    assert_eq!(get(&h.at("/open.txt"), &NoWallet).unwrap(), b"everyone");
    assert_eq!(get(&h.at("/sub/a.txt"), &NoWallet).unwrap(), b"sub");
    assert!(why(get(&h.at("/secret.txt"), &NoWallet)).contains("asks for a proof"));
    assert_eq!(get(&h.at("/secret.txt"), &wallet(5, 1990, 2008)).unwrap(), b"SECRET-TEXT");
    assert!(why(get(&h.at("/secret.txt"), &wallet(6, 2015, 2008))).contains("you do not meet the condition"));
    assert!(why(get(&h.at("/secret.txt"), &wallet(6, 1990, 2008))).contains("not on the issuer's list")); // changing the year does not help
    // a user with a modified wallet: a made-up proof or one from another connection
    struct Raw(Shown);
    impl Wallet for Raw { fn prove(&self, _: &Url, _: &Need, _: Fr, _: Fetch) -> Proof { Ok(self.0.clone()) } }
    struct Tap(User, Mutex<Shown>);
    impl Wallet for Tap { fn prove(&self, u: &Url, n: &Need, a: Fr, k: Fetch) -> Proof { let p = self.0.prove(u, n, a, k)?; *self.1.lock().unwrap() = p.clone(); Ok(p) } }
    let tap = Tap(wallet(5, 1990, 2008), Mutex::default());
    get(&h.at("/secret.txt"), &tap).unwrap();
    let good = tap.1.into_inner().unwrap();
    let same = |marks, proof| Shown { marks, outs: vec![], proof };
    for p in [Shown::default(), same(vec![0.into()], vec![0; 128]), same(vec![], good.proof.clone()), Shown { marks: vec![], outs: vec![0.into()], proof: good.proof.clone() }, good] { assert_eq!(why(get(&h.at("/secret.txt"), &Raw(p))), "403 INVALID_PROOF"); }
}

#[test]
fn odd_paths_do_not_get_around_the_rule() {
    let h = host("path", 2, 2008);
    for p in ["/SECRET.txt", "//secret.txt", "/./secret.txt", "/sub/../secret.txt", "/secret.txt/", "/secret.txt?", "/%73ecret.txt", "/.zkp-key", "/outside", "/../../etc/hosts", "/sub", "/", ""] {
        assert_eq!(why(get(&h.at(p), &NoWallet)), "404 NO_PAGE", "{p}");
    }
    // a misspelled rule does not silently leave a page open
    let try_ = |p: &str, r: Rule, i: Option<&Path>, u: Option<&Path>| Site::new([1; 32], &h.dir, HashMap::from([(p.to_string(), r)]), i, &store(), u);
    let (i, u) = (h.issuer(), h.dir.join(".x"));
    assert!(try_("/secre.txt", rule(2008), Some(&i), None).is_err() && try_("/secret.txt", rule(2008), Some(&i), None).is_ok());
    assert!(try_("/secret.txt", rule(2008), None, None).is_err()); // no issuer
    let once = || member(Once::Ever);
    assert!(try_("/secret.txt", once(), Some(&i), None).is_err() && try_("/secret.txt", once(), Some(&i), Some(&u)).is_ok()); // no one-time use without a log
    // missing or extra value, broken program, one-time use without a mark
    let own = |p: &str, k: &[(&str, u64)], once| Rule { program: p.into(), public: k.iter().map(|(k, v)| (k.to_string(), Fr::from(*v))).collect(), once };
    for r in [own(AGE, &[], Once::No), own(MEMBER, &[("limit", 1)], Once::No), own("asert 1 == 1", &[], Once::No), own("secret x\nassert x == 1", &[], Once::Ever)] { assert!(try_("/secret.txt", r, Some(&i), Some(&u)).is_err()); }
    for u in ["http://x", "zkp://ab@h:1/", "zkp://h:1/", &format!("zkp://{}@h/", "0".repeat(64)), &format!("zkp://{}@h:99999/", "0".repeat(64)), &format!("zkp://{}@h:1/a\nb: c", "0".repeat(64))] { assert!(Url::parse(u).is_none(), "{u}"); }
}

/// Someone in the middle sees every byte; they can read neither the path, nor the proof, nor the page, and can change nothing.
#[test]
fn the_network_sees_nothing_and_cannot_change_anything() {
    let h = host("net", 3, 2008);
    let real = h.at("/secret.txt");
    let run = |flip: Option<usize>| {
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        let (at, seen) = (l.local_addr().unwrap(), Arc::new(Mutex::new(vec![])));
        let (to, log) = (real.host.clone(), seen.clone());
        std::thread::spawn(move || {
            let (a, b) = (l.accept().unwrap().0, TcpStream::connect(to).unwrap());
            let pipe = |mut x: TcpStream, mut y: TcpStream, log: Arc<Mutex<Vec<u8>>>, flip: Option<usize>| move || {
                let (mut b, mut n) = ([0; 4096], 0);
                while let Ok(k) = x.read(&mut b) {
                    if k == 0 { break; }
                    if let Some(f) = flip.filter(|f| (n..n + k).contains(f)) { b[f - n] ^= 1; }
                    n += k;
                    log.lock().unwrap().extend(&b[..k]);
                    if y.write_all(&b[..k]).is_err() { break; }
                }
                let _ = y.shutdown(std::net::Shutdown::Both);
            };
            std::thread::spawn(pipe(a.try_clone().unwrap(), b.try_clone().unwrap(), log.clone(), None));
            pipe(b, a, log, flip)();
        });
        let r = get(&Url { host: at.to_string(), ..real.clone() }, &wallet(5, 1990, 2008));
        let v = seen.lock().unwrap().clone();
        (r, v)
    };
    let (r, seen) = run(None);
    assert_eq!(r.unwrap(), b"SECRET-TEXT");
    // short words also occur by chance in megabytes of encrypted data
    for w in ["secret.txt", "401 PROVE", "PROOF\n", "SECRET-TEXT", "member card"] { assert!(!seen.windows(w.len()).any(|x| x == w.as_bytes()), "{w}"); }
    for f in [4, 20, 40, 60, 150] { assert!(run(Some(f)).0.is_err(), "byte {f}"); }
    // no connection if the key in the address belongs to another site
    let other = host("fake", 4, 2008);
    assert!(get(&Url { host: other.at("/").host, ..real }, &wallet(5, 1990, 2008)).is_err());
}

/// A malicious site cannot enter another site with a proof the user showed it: `ask` is bound to the connection.
#[test]
fn a_site_cannot_reuse_a_visitors_proof_elsewhere() {
    let (good, evil) = (host("good", 5, 2008), host("evil", 6, 2008));
    /// The connection a malicious site opens to a good one: it gets the requested proof from the victim as if for its own site.
    struct Relay<'a>(&'a Host, User);
    impl Wallet for Relay<'_> {
        fn prove(&self, _: &Url, _: &Need, _: Fr, _: Fetch) -> Proof {
            struct Tap<'a>(&'a User, Mutex<Shown>);
            impl Wallet for Tap<'_> { fn prove(&self, u: &Url, n: &Need, a: Fr, k: Fetch) -> Proof { let p = self.0.prove(u, n, a, k)?; *self.1.lock().unwrap() = p.clone(); Ok(p) } }
            let t = Tap(&self.1, Mutex::default());
            get(&self.0.at("/secret.txt"), &t).unwrap();
            Ok(t.1.into_inner().unwrap())
        }
    }
    assert_eq!(why(get(&good.at("/secret.txt"), &Relay(&evil, wallet(5, 1990, 2008)))), "403 INVALID_PROOF");
}

#[test]
fn a_curious_site_cannot_search_for_the_birth_year() {
    let w = person(5, 1990);
    let u = Url::parse(&format!("zkp://{}@h:1/", "0".repeat(64))).unwrap();
    let need = |limit: u64, once, l: List| Need { program: AGE.into(), public: vec![limit.into()], once, list: Some(l), bans: vec![] };
    let base = need(2008, Once::No, signed(1, list()));
    let yes = Card { allow: Some(base.id()), ..w.clone() };
    // once `KEYS` is reached the wallet has agreed; no key is given, so no proof is made
    let asks = |c: &Card, n: &Need| { let mut asked = false; let r = c.prove(&u, n, 1.into(), &mut || { asked = true; Err(std::io::ErrorKind::Other.into()) }); assert!(r.is_err()); asked };
    let more = [list(), vec![card(7, 1970)]].concat();
    assert!(asks(&yes, &base) && asks(&yes, &need(2008, Once::No, signed(2, more))));
    assert!(!asks(&w, &base)); // no consent
    for y in [1980u64, 1990, 2000, 2009] { assert!(!asks(&yes, &need(y, Once::No, signed(1, list())))); }
    let day = |d| need(2008, Once::Day(d), signed(1, list()));
    assert!(!asks(&yes, &day(today()))); // the entry limit is part of the consent
    let yes_day = Card { allow: Some(day(0).id()), ..w.clone() };
    assert!(asks(&yes_day, &day(today())) && !asks(&yes_day, &day(today() + 2)));
    // a list the site made up, another issuer's, changed within the same version, or old
    let newer = Card { list: Some(signed(3, list())), ..yes.clone() };
    assert!(!asks(&newer, &base) && !asks(&yes, &need(2008, Once::No, signed(1, list()[..1].to_vec()))));
    let other = need(2008, Once::No, List::sign(&[78; 32], 2, list()));
    assert!(!asks(&Card { allow: Some(other.id()), ..w.clone() }, &other));
    let mut b = signed(2, list()).bytes();
    assert!(List::read(&b).is_some());
    for i in [3, 39, 60, 110, 167] { b[i] ^= 1; assert!(List::read(&b).is_none(), "{i}"); b[i] ^= 1; }
    // a condition that fails, a site that asks for a list but gives none, or with a missing value
    assert!(!asks(&Card { facts: vec![("born".into(), 2015)], sk: 6.into(), ..yes.clone() }, &base));
    for n in [Need { list: None, ..base.clone() }, Need { public: vec![], ..base.clone() }, Need { program: format!("{AGE} # hidden remark"), ..base.clone() }] { assert!(!asks(&Card { allow: Some(n.id()), ..w.clone() }, &n)); }
}

/// Records the mark the wallet shows.
struct Mark(User, Mutex<Vec<Fr>>);
impl Wallet for Mark { fn prove(&self, u: &Url, n: &Need, a: Fr, k: Fetch) -> Proof { let p = self.0.prove(u, n, a, k)?; self.1.lock().unwrap().push(p.marks[0]); Ok(p) } }

#[test]
fn single_use_pages_open_once_per_member() {
    let mut h = host("one", 8, 2008);
    let (a, b) = (wallet(5, 1990, 2008), wallet(6, 2015, 2008));
    // eight attempts at once: exactly one enters
    let ok = std::thread::scope(|s| { let hs: Vec<_> = (0..8).map(|_| s.spawn(|| get(&h.at("/once.txt"), &a))).collect(); hs.into_iter().map(|x| x.join().unwrap()).filter(|r| match r { Ok(p) => p == b"once", Err(e) => { assert_eq!(e.to_string(), "409 ALREADY_ENTERED"); false } }).count() });
    assert_eq!(ok, 1);
    assert_eq!(get(&h.at("/once.txt"), &b).unwrap(), b"once");
    // a short address gives no separate entry
    assert!(visit(&h.at("/sub/"), &a).unwrap().0.path == "/sub/index.html");
    for p in ["/sub/", "/sub/index.html"] { assert_eq!(why(get(&h.at(p), &a)), "409 ALREADY_ENTERED"); }
    get(&h.at("/day.txt"), &a).unwrap();
    // an unfinished log line is dropped, complete ones stay
    let f = h.dir.join(".used");
    std::fs::write(&f, std::fs::read_to_string(&f).unwrap() + "half").unwrap();
    h.start(2008);
    for w in [&a, &b] { assert_eq!(why(get(&h.at("/once.txt"), w)), "409 ALREADY_ENTERED"); }
    let day = today();
    let r = get(&h.at("/day.txt"), &a);
    if day == today() { assert_eq!(why(r), "409 ALREADY_ENTERED"); } // unless midnight has passed
    assert!(!std::fs::read_to_string(&f).unwrap().contains("half"));
    // the write was cut in the middle of a letter: used proofs are still refused
    let whole = std::fs::read(&f).unwrap();
    std::fs::write(&f, [&whole[..], b"yar\xc4"].concat()).unwrap();
    h.start(2008);
    assert_eq!(why(get(&h.at("/once.txt"), &a)), "409 ALREADY_ENTERED");
    // with a damaged or unreadable log the site does not open and does not delete it; it used to be treated as empty and reset
    let open = |f: &Path| Site::new([8; 32], &h.dir, HashMap::from([("/once.txt".into(), member(Once::Ever))]), Some(&h.issuer()), &store(), Some(f)).map(|_| ());
    let mut bad = whole.clone();
    bad[0] = 0xff;
    let g = h.dir.join(".damaged");
    std::fs::write(&g, &bad).unwrap();
    assert!(open(&g).is_err());
    assert_eq!(std::fs::read(&g).unwrap(), bad);
    assert!(open(&h.dir).is_err());
    std::fs::write(&g, &whole).unwrap();
    open(&g).unwrap();
}

/// Marks do not link a person across sites, pages or unlimited entries; a made-up mark is refused.
#[test]
fn marks_do_not_link_a_visitor() {
    let (x, y) = (host("one", 9, 2008), host("two", 10, 2008));
    let w = Mark(wallet(5, 1990, 2008), Mutex::default());
    for u in [x.at("/once.txt"), y.at("/once.txt"), x.at("/day.txt"), x.at("/sub/")] { get(&u, &w).unwrap(); }
    for _ in 0..2 { get(&x.at("/member.txt"), &w).unwrap(); get(&x.at("/secret.txt"), &w).unwrap(); }
    let m = w.1.into_inner().unwrap();
    assert!(m[4..].iter().all(|k| *k == Fr::from(0)));
    assert!((0..4).all(|i| m[i] != Fr::from(0) && !m[..i].contains(&m[i])));
    struct Lie(User);
    impl Wallet for Lie { fn prove(&self, u: &Url, n: &Need, a: Fr, k: Fetch) -> Proof { let mut p = self.0.prove(u, n, a, k)?; p.marks[0] += Fr::from(1); Ok(p) } }
    assert_eq!(why(get(&x.at("/once.txt"), &Lie(wallet(6, 2015, 2008)))), "403 INVALID_PROOF");
    get(&x.at("/once.txt"), &wallet(6, 2015, 2008)).unwrap(); // an invalid proof does not use up the entry
}

#[test]
fn members_join_and_leave_without_a_restart() {
    let h = host("new", 11, 2008);
    let (late, early) = (wallet(7, 1970, 2008), wallet(6, 2015, 2008));
    assert!(why(get(&h.at("/member.txt"), &late)).contains("not on the issuer's list"));
    get(&h.at("/member.txt"), &early).unwrap();
    let new = vec![list()[0], 0.into(), card(7, 1970)]; // 6 removed, 7 added
    write_list(&h.issuer(), &signed(2, new.clone()));
    assert_eq!(get(&h.at("/member.txt"), &late).unwrap(), b"membersonly"); // the old list at hand is enough
    assert!(why(get(&h.at("/member.txt"), &early)).contains("not on the issuer's list"));
    // the site does not switch to a damaged, old or other issuer's list
    for l in ["damaged".to_string(), signed(1, list()).text(), List::sign(&[78; 32], 9, list()).text(), signed(3, list()).text().replace("v1 ", "v1  ")] {
        std::fs::write(h.issuer(), l).unwrap();
        assert!(get(&h.at("/member.txt"), &late).is_ok() && get(&h.at("/member.txt"), &early).is_err());
    }
}

/// A self-written program: each member votes once, the vote is logged, a made-up vote is refused.
#[test]
fn a_page_can_ask_for_any_program() {
    let h = host("vote", 13, 2008);
    let vote = |sk, born, v| { let mut w = wallet(sk, born, 2008); w.card.typed = HashMap::from([("choice".into(), v)]); w };
    assert!(why(get(&h.at("/vote.txt"), &wallet(5, 1990, 2008))).contains("choice"));
    assert!(why(get(&h.at("/vote.txt"), &vote(5, 1990, 4))).contains("assert choice"));
    struct Lie(User);
    impl Wallet for Lie { fn prove(&self, u: &Url, n: &Need, a: Fr, k: Fetch) -> Proof { let mut p = self.0.prove(u, n, a, k)?; p.outs[0] = 3.into(); Ok(p) } }
    assert_eq!(why(get(&h.at("/vote.txt"), &Lie(vote(5, 1990, 2)))), "403 INVALID_PROOF");
    // sending a mark as an output: the total number of public values is the same, but the site would think there is no mark and not log it
    struct Shift(User);
    impl Wallet for Shift { fn prove(&self, u: &Url, n: &Need, a: Fr, k: Fetch) -> Proof { let mut p = self.0.prove(u, n, a, k)?; p.outs = [p.marks.split_off(0), p.outs].concat(); Ok(p) } }
    assert_eq!(why(get(&h.at("/once.txt"), &Shift(wallet(5, 1990, 2008)))), "403 INVALID_PROOF");
    assert_eq!(get(&h.at("/vote.txt"), &vote(5, 1990, 2)).unwrap(), b"vote taken");
    assert_eq!(why(get(&h.at("/vote.txt"), &vote(5, 1990, 1))), "409 ALREADY_ENTERED");
    get(&h.at("/vote.txt"), &vote(6, 2015, 3)).unwrap();
    let log = zkproto::chain::read(&h.dir.join(".used")).unwrap().text;
    assert_eq!(log.lines().filter(|l| !l.is_empty()).map(|l| l.split_once(' ').unwrap().1).collect::<Vec<_>>(), ["/vote.txt choice=2", "/vote.txt choice=3"]);
}

/// A malicious site's proving key: it cannot crash the client or make it send a broken proof.
#[test]
fn a_bad_proving_key_sends_nothing() {
    let u = Url::parse(&format!("zkp://{}@h:1/", "0".repeat(64))).unwrap();
    let n = Need { program: MEMBER.into(), public: vec![], once: Once::No, list: Some(signed(1, list())), bans: vec![] };
    let c = Card { allow: Some(n.id()), ..person(5, 1990) };
    let good = lang::setup(&lang::Lang::parse(MEMBER).unwrap()).unwrap();
    let other = lang::setup(&lang::Lang::parse("secret x\nassert x == x").unwrap()).unwrap();
    let show = |k: Vec<u8>| c.prove(&u, &n, 1.into(), &mut || Ok(k.clone()));
    show(good.clone()).unwrap();
    let edit = |at: usize, v: &[u8]| { let mut k = good.clone(); k[at..at + v.len()].copy_from_slice(v); k };
    let (abc, inf) = (64 + 3 * 128, { let mut b = [0u8; 64]; b[63] = 0x40; b }); // the point at infinity
    let abc_n = u64::from_le_bytes(good[abc..abc + 8].try_into().unwrap()) as usize;
    let delta = abc + 8 + abc_n * 64 + 64;
    let a0 = delta + 64 + 8;
    let swapped = { let (x, y) = (good[a0 + 256..a0 + 320].to_vec(), good[a0 + 320..a0 + 384].to_vec()); let mut k = good.clone(); assert!(x != y); k[a0 + 256..a0 + 320].copy_from_slice(&y); k[a0 + 320..a0 + 384].copy_from_slice(&x); k };
    // The real attack: beta, delta and the B query zero. Then B = 0, the equation always holds, and the unblinded A = sum(secret_i * A_i) lets the site read the secrets.
    let leaky = {
        let mut k = good.clone();
        let mut zero = |at: usize, size: usize, n: usize| for i in 0..n { let p = &mut k[at + i * size..at + (i + 1) * size]; p.fill(0); p[size - 1] = 0x40; };
        zero(64, 128, 1); zero(320, 128, 1); zero(abc + 8, 64, abc_n); zero(delta - 64, 64, 2);
        let n = |at: usize| u64::from_le_bytes(good[at..at + 8].try_into().unwrap()) as usize;
        let b1 = a0 + n(a0 - 8) * 64 + 8;
        let b2 = b1 + n(b1 - 8) * 64 + 8;
        zero(b1, 64, n(b1 - 8)); zero(b2, 128, n(b2 - 8));
        k
    };
    assert!(lang::keys(&leaky).is_some()); // it passes the decoder; the delta check is what stops it
    for (i, k) in [vec![], good[..good.len() - 1].to_vec(), edit(abc, &[255; 8]), edit(a0 - 8, &(1u64 << 40).to_le_bytes()), edit(delta, &inf), edit(500, &[9; 40]), other, swapped, leaky].into_iter().enumerate() { assert!(show(k).is_err(), "{i}"); }
}

#[test]
fn the_browser_bridge_shows_nothing_without_consent() {
    let h = host("bridge", 12, 2008);
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = l.local_addr().unwrap().port();
    let g = Arc::new(Gateway::new(Some(person(5, 1990)), port));
    let home = g.home().split_once(&port.to_string()).unwrap().1.to_string();
    std::thread::spawn(move || g.serve(l));
    let raw = |head: String, body: &str| { let mut s = TcpStream::connect(("127.0.0.1", port)).unwrap(); s.write_all(format!("{head}Content-Length: {}\r\n\r\n{body}", body.len()).as_bytes()).unwrap(); let mut o = String::new(); let _ = s.read_to_string(&mut o); o }; // a single write: once the bridge reads a bad request and closes, the remaining pieces would be dropped
    let me = format!("Host: 127.0.0.1:{port}\r\n");
    let at = |p: &str| h.at(p);
    let path = |p: &str| { let u = at(p); format!("{home}{}@{}{}", h.url[6..].split('@').next().unwrap(), u.host, p) };
    let ask = |p: &str| raw(format!("GET {} HTTP/1.1\r\n{me}", path(p)), "");
    let post = |p: &str, b: &str| raw(format!("POST {} HTTP/1.1\r\n{me}", path(p)), b);
    assert!(ask("/open.txt").ends_with("everyone"));
    assert!(ask("/none.txt").starts_with("HTTP/1.1 404"));
    let page = ask("/secret.txt");
    assert!(page.contains("2008") && page.contains("one of the 2 people") && page.contains("the list is very short") && !page.contains("SECRET-TEXT") && !page.contains("1990"));
    let secret = page.split("name=consent value=").nth(1).unwrap()[..64].to_string();
    let of = |p: &str| p.split("name=need value=").nth(1).unwrap()[..64].to_string();
    let (need, one_need) = (of(&page), of(&ask("/once.txt")));
    let ok = format!("consent={secret}&need={need}");
    // consent without the secret, with a wrong secret, or for a condition other than the one shown is refused
    for b in ["", &format!("need={need}"), &format!("consent={}&need={need}", "0".repeat(64)), &format!("consent={secret}&need={one_need}"), &format!("consent={secret}")] { assert!(!post("/secret.txt", b).contains("SECRET-TEXT"), "{b}"); }
    let r = post("/secret.txt", &ok);
    assert!(r.ends_with("SECRET-TEXT") && r.contains("Content-Security-Policy: sandbox; default-src 'none'"));
    // seeing the screen without approving does not use up the entry; an approval works once
    for _ in 0..2 { assert!(ask("/once.txt").contains("only once")); }
    let one = format!("consent={secret}&need={one_need}");
    assert!(post("/once.txt", &one).ends_with("once"));
    assert!(post("/once.txt", &one).starts_with("HTTP/1.1 403"));
    // DNS tricks, line injection, script injection, malformed requests
    assert!(raw(format!("GET {} HTTP/1.1\r\nHost: evil.example:{port}\r\n", path("/open.txt")), "").starts_with("HTTP/1.1 421"));
    assert!(!ask("/<b>x</b>").contains("<b>x") && !ask("/<script>x</script>").contains("<script>") && !ask("/%0d%0aSet-Cookie:%20a").contains("Set-Cookie: a"));
    for t in ["/", "/x", "/%zz", "*", "/%"] { assert!(raw(format!("GET {t} HTTP/1.1\r\n{me}"), "").starts_with("HTTP/1.1 "), "{t}"); }
    raw("\r\n".into(), "");
    // zkp:// links within the site stay in the bridge
    let html = post("/sub/index.html", &one);
    // a self-written program: its text, its question and the value sent in the clear are on the screen; text written by the site cannot become a tag
    let p = ask("/vote.txt");
    assert!(p.contains("Sent in the clear") && p.contains("assert choice &gt;= 1") && p.contains("Which &lt;book&gt;?") && !p.contains("<book>"));
    let vote = format!("consent={secret}&need={}", of(&p));
    assert!(post("/vote.txt", &format!("{vote}&i_choice=9")).contains("you do not meet the condition"));
    assert!(post("/vote.txt", &format!("{vote}&i_choice=2")).ends_with("vote taken"));
    // an array is asked for in one box; separated by lines, spaces or commas
    let p = ask("/array.txt");
    assert!(p.contains("Three &lt;numbers&gt; (3 numbers") && p.matches("<textarea").count() == 1 && !p.contains("i_k_1") && p.contains("w = 501, 502,") && p.contains(", 540<"));
    let array = format!("consent={secret}&need={}", of(&p));
    for v in ["510%2C520%2C530", "510+520%0D%0A530%0D%0A", "510,520,530"] { assert!(post("/array.txt", &format!("{array}&i_k={v}")).ends_with("array ok"), "{v}"); }
    for (v, why) in [("510+520+531", "(i=3)"), ("510+520", "3 values needed, 2"), ("510", "3 values needed, 1"), ("510+x+530", "you must fill in this value"), ("510+520+530+540", "3 values needed, 4"), ("", "you must fill in this value")] {
        let r = post("/array.txt", &format!("{array}&i_k={v}"));
        assert!(r.contains(why) && !r.contains("array ok"), "{v} {r}");
    }
    assert!(html.contains("<a href=\"../../x\">") && !html.contains(&home), "{html}");
    // a request without the ticket connects nowhere
    let r = raw(format!("GET /{} HTTP/1.1\r\n{me}", &path("/open.txt")[home.len()..]), "");
    assert!(r.starts_with("HTTP/1.1 403") && !r.contains(home.trim_matches('/')) && !r.contains("everyone"));
    let r = raw(format!("GET {home}?address=zkp%3A%2F%2F{} HTTP/1.1\r\n{me}", &path("/open.txt")[home.len()..]), "");
    assert!(r.contains(&format!("Location: {}\r\n", path("/open.txt"))), "{r}");
}

#[test]
fn garbage_does_not_stop_the_site() {
    let h = host("junk", 7, 2008);
    let at = h.at("/").host;
    let mut hold = vec![];
    for b in [&b""[..], b"GET / HTTP/1.1\r\n\r\n", &[0; 4], &[0, 0, 0, 40], &[255; 64], &[&[0, 0, 0, 80][..], &[0; 80]].concat(), &[&[0, 0, 0, 80][..], &[9; 80]].concat()] {
        let mut s = TcpStream::connect(&at).unwrap();
        let _ = s.write_all(b);
        hold.push(s); // half-open connections stay open
    }
    assert_eq!(get(&h.at("/open.txt"), &NoWallet).unwrap(), b"everyone");
}

/// `times 3`: three entries a day that the site cannot link to each other; the card keeps count, and the program stops a card that does not.
#[test]
fn a_page_opens_a_few_times_without_linking_the_visits() {
    let h = host("times", 10, 2008);
    let (u, file) = (h.at("/three.txt"), h.dir.join(".turns"));
    let with = |f: &Path| { let mut w = wallet(5, 1990, 2008); w.card.turns = Some(f.into()); w };
    let marks = || zkproto::chain::lines(&h.dir.join(".used")).unwrap().iter().map(|l| l.split(' ').next().unwrap().to_string()).collect::<std::collections::HashSet<_>>();
    assert!(why(get(&u, &wallet(5, 1990, 2008))).contains("no file to record"));
    // someone who does not meet the condition uses up nothing
    let mut no = with(&file);
    no.card.facts = vec![("born".into(), 1991)];
    assert!(why(get(&u, &no)).contains("not on the issuer's list"));
    assert!(!file.exists());
    // at the same time: every visit takes another number
    std::thread::scope(|s| { let v: Vec<_> = (0..3).map(|_| s.spawn(|| get(&u, &with(&file)).unwrap())).collect(); for x in v { assert_eq!(x.join().unwrap(), b"article"); } });
    assert_eq!(marks().len(), 3);
    assert!(why(get(&u, &with(&file))).contains("all 3 entries"));
    assert_eq!(get(&h.at("/trio.txt"), &with(&file)).unwrap(), b"trio"); // another page is counted separately
    let t = std::fs::read_to_string(&file).unwrap();
    assert!(t.lines().count() == 4 && !t.contains(&h.url[6..70]) && !t.contains("three"));
    // a copy of the card that did not see those visits gets no fourth entry
    let copy = h.dir.join(".copy");
    for _ in 0..3 { assert!(why(get(&u, &with(&copy))).contains("another device")); }
    assert!(why(get(&u, &with(&copy))).contains("all 3 entries"));
    assert_eq!(marks().len(), 4);
    // a damaged record is not an empty one
    std::fs::write(&copy, "x 1").unwrap();
    assert!(why(get(&h.at("/trio.txt"), &with(&copy))).contains("damaged"));
    // old days leave the record
    std::fs::write(&copy, format!("{0} 1 {1}\n{0} 2 {2}\n{0} 1 0\n", "ab", today() - 3, today())).unwrap();
    assert!(why(get(&h.at("/trio.txt"), &with(&copy))).contains("another device"));
    assert_eq!(std::fs::read_to_string(&copy).unwrap().lines().filter(|l| l.starts_with("ab ")).count(), 2);
    // without an entry limit the site could not count
    let free = HashMap::from([("/three.txt".to_string(), times(Once::No))]);
    assert!(Site::new([10; 32], &h.dir, free, Some(&h.issuer()), &store(), None).is_err_and(|e| e.to_string().contains("entry limit")));
}
/// Connections that stay silent, or ask for a page and never read it, fill the site. Real visitors still get in, also with a proof.
#[test]
fn silent_connections_do_not_shut_visitors_out() {
    let h = host("silent", 8, 2008);
    let at = h.at("/").host;
    let hold: Vec<_> = (0..200).map(|i| { let mut s = TcpStream::connect(&at).unwrap(); if i % 2 == 0 { let _ = s.write_all(&[0, 0]); } s }).collect();
    std::thread::sleep(std::time::Duration::from_millis(300));
    for _ in 0..3 { assert_eq!(get(&h.at("/open.txt"), &NoWallet).unwrap(), b"everyone"); }
    assert_eq!(get(&h.at("/secret.txt"), &wallet(5, 1990, 2008)).unwrap(), b"SECRET-TEXT");
    drop(hold);
}
/// A site that sends its answer byte by byte cannot hold a visitor for as long as it likes.
#[test]
fn a_dripping_site_is_left_on_time() {
    use std::time::{Duration, Instant};
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let u = Url::parse(&format!("zkp://{}@{}/", "09".repeat(32), l.local_addr().unwrap())).unwrap();
    std::thread::spawn(move || for mut s in l.incoming().flatten() {
        let _ = s.write_all(&[0, 16, 0, 0]);
        while s.write_all(&[1]).is_ok() { std::thread::sleep(Duration::from_millis(50)); }
    });
    let t = Instant::now();
    assert!(visit_within(&u, &NoWallet, Duration::from_secs(2)).is_err());
    assert!(t.elapsed() >= Duration::from_secs(1) && t.elapsed() < Duration::from_secs(10), "{:?}", t.elapsed());
}

/// A misbehaving visitor of unknown identity: the site bans that visit, its owner cannot enter again, and who it is stays hidden.
#[test]
fn a_visit_can_be_banned_without_knowing_the_visitor() {
    const TALK: &str = "secret born\nlist members\nmember card(id(me), born)\nunbanned\nmark me";
    let dir = std::env::temp_dir().join(format!("zkp-web-ban-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for f in ["comment.txt", "day.txt", "member.txt"] { std::fs::write(dir.join(f), f).unwrap(); }
    std::fs::write(dir.join("talk.zk"), TALK).unwrap();
    std::fs::write(dir.join(".zkp"), "/comment.txt prove talk.zk\n/day.txt prove talk.zk daily\n/member.txt member once\n").unwrap();
    std::fs::write(dir.join(".zkp-key"), "09".repeat(32)).unwrap();
    write_list(&dir.join(".list"), &signed(1, list()));
    let (used, bans) = (dir.join(".zkp-used"), dir.join(".zkp-bans"));
    let open = |key: u8| {
        let r = |p: &str, once| Rule { program: p.into(), public: HashMap::new(), once };
        let rules = HashMap::from([("/comment.txt".into(), r(TALK, Once::No)), ("/day.txt".into(), r(TALK, Once::Day(0))), ("/member.txt".into(), r(MEMBER, Once::Ever))]);
        let s = Arc::new(Site::new([key; 32], &dir, rules, Some(&dir.join(".list")), &store(), Some(&used)).unwrap().with_bans(&bans).unwrap());
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        let u = format!("zkp://{}@{}", s.id(), l.local_addr().unwrap());
        std::thread::spawn(move || s.serve(l));
        u
    };
    struct Yes(Card);
    impl Wallet for Yes { fn prove(&self, u: &Url, n: &Need, a: Fr, k: Fetch) -> Proof { Card { allow: Some(n.id()), ..self.0.clone() }.prove(u, n, a, k) } }
    let site = open(9);
    let go = |site: &str, p: &str, sk, born| get(&Url::parse(&format!("{site}{p}")).unwrap(), &Yes(person(sk, born)));
    // 5 and 6 enter; the site tells the two visits apart but does not know whose they are
    for (sk, born) in [(5, 1990), (6, 2015)] { go(&site, "/member.txt", sk, born).unwrap(); }
    go(&site, "/day.txt", 6, 2015).unwrap();
    let zkp = |a: &[&str]| { let o = std::process::Command::new(env!("CARGO_BIN_EXE_zkp")).args(a).output().unwrap(); (o.status.success(), String::from_utf8([o.stdout, o.stderr].concat()).unwrap()) };
    let d = dir.to_str().unwrap();
    assert_eq!(zkp(&["visits", d]).1, "1\t/member.txt\n2\t/member.txt\n3\t/day.txt\n");
    assert!(!zkp(&["ban", d, "0"]).0 && !zkp(&["ban", d, "4"]).0 && !zkp(&["unban", d, "1"]).0);
    assert_eq!(zkp(&["ban", d, "1"]), (true, "visits banned: 1\n".into()));
    // on a page whose first mark is not `mark me` a ban would have no effect; it is not silently accepted
    let rules = std::fs::read_to_string(dir.join(".zkp")).unwrap();
    std::fs::write(dir.join("other.zk"), "mark hash(me, 1)").unwrap();
    std::fs::write(dir.join(".zkp"), "/member.txt prove other.zk once").unwrap();
    assert!(zkp(&["ban", d, "2"]).1.contains("mark me"));
    std::fs::write(dir.join(".zkp"), rules).unwrap();
    // a running site learns of it without a restart; the unlimited page closes too
    assert!(why(go(&site, "/comment.txt", 5, 1990)).contains("has banned"));
    assert!(why(go(&site, "/day.txt", 5, 1990)).contains("has banned"));
    go(&site, "/comment.txt", 6, 2015).unwrap();
    // a banned user with a modified wallet pretends the list is empty and makes a proof: the site refuses it
    struct Blind(Card);
    impl Wallet for Blind { fn prove(&self, u: &Url, n: &Need, a: Fr, k: Fetch) -> Proof { assert_eq!(n.bans.len(), 1); Yes(self.0.clone()).prove(u, &Need { bans: vec![], ..n.clone() }, a, k) } }
    assert_eq!(why(get(&Url::parse(&format!("{site}/comment.txt")).unwrap(), &Blind(person(5, 1990)))), "403 INVALID_PROOF");
    // marks from another site cannot be brought in: the client computes the scope itself
    let far = open(10);
    go(&far, "/comment.txt", 5, 1990).unwrap();
    // a visit to a daily page can be banned too; a damaged file does not lift bans
    assert_eq!(zkp(&["ban", d, "3"]).1, "visits banned: 2\n");
    let text = std::fs::read_to_string(&bans).unwrap();
    assert!(why(go(&site, "/comment.txt", 6, 2015)).contains("has banned"));
    std::fs::write(&bans, "damaged").unwrap();
    assert!(why(go(&site, "/comment.txt", 6, 2015)).contains("has banned"));
    std::fs::remove_file(&bans).unwrap();
    assert!(why(go(&site, "/comment.txt", 6, 2015)).contains("has banned"));
    std::fs::write(&bans, text).unwrap();
    // probing: the client records the first hit; when the site changes its list and asks again it gets no answer
    let hits = dir.join("alice.ban");
    let alice = || Yes(Card { hits: Some(hits.clone()), ..person(5, 1990) });
    let go5 = |site: &str, p: &str| get(&Url::parse(&format!("{site}{p}")).unwrap(), &alice());
    assert!(why(go5(&site, "/comment.txt")).contains("no proof was sent"));
    assert_eq!(std::os::unix::fs::PermissionsExt::mode(&std::fs::metadata(&hits).unwrap().permissions()) & 0o777, 0o600);
    assert_eq!(zkp(&["unban", d, "1"]).1, "visits banned: 1\n");
    go(&site, "/comment.txt", 5, 1990).unwrap(); // a client without the record would answer: the ban was really lifted
    for _ in 0..2 { assert!(why(go5(&site, "/comment.txt")).contains("earlier visits before")); }
    go5(&far, "/comment.txt").unwrap(); // other sites are not affected
    assert!(why(go5(&site, "/member.txt")).contains("ALREADY")); // nor is a page that does not ask for `unbanned`
    let at = Url::parse(&format!("{site}/")).unwrap().site;
    assert!(alice().0.forgive(&at).unwrap() && !alice().0.forgive(&at).unwrap());
    go5(&site, "/comment.txt").unwrap();
    // an unreadable or unwritable record does not silently lift the protection
    std::fs::remove_file(&hits).unwrap();
    std::fs::create_dir(&hits).unwrap();
    assert!(!why(go5(&site, "/comment.txt")).contains("earlier visits before"));
    std::fs::remove_dir(&hits).unwrap();
    assert_eq!(zkp(&["ban", d, "1"]).1, "visits banned: 2\n");
    let lost = Yes(Card { hits: Some(dir.join("none/x")), ..person(5, 1990) });
    assert!(why(get(&Url::parse(&format!("{site}/comment.txt")).unwrap(), &lost)).contains("could not be recorded"));
    // the consent screen states the number of bans; no list can be attached to a program without `unbanned`
    let n = Need { program: TALK.into(), public: vec![], once: Once::No, list: Some(signed(1, list())), bans: vec![Ban { path: "/a".into(), once: Once::Ever, mark: 5.into() }] };
    assert!(describe(&n).contains("the 1 earlier visits banned"));
    let u = Url::parse(&format!("{site}/member.txt")).unwrap();
    assert!(person(6, 2015).preview(&u, &n).is_ok() && person(6, 2015).preview(&u, &Need { program: MEMBER.into(), ..n }).is_err());
    for b in ["ever 05 /a", &format!("no {} /a", "0".repeat(63) + "5"), &format!("ever {} /a", "0".repeat(64)), &format!("ever {} a", "0".repeat(63) + "5")] { assert!(Ban::list(b).is_none(), "{b}"); }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A site with guards: the page is not served before the entry reaches the guards; an entry is not used up while guards are down; a site whose log is lost or old admits nobody twice.
#[test]
fn a_guarded_site_never_forgets_an_entry() {
    use zkproto::{copy::restore, guard, node::Network, web::UNGUARDED};
    struct Kill(std::process::Child);
    impl Drop for Kill { fn drop(&mut self) { let _ = self.0.kill(); let _ = self.0.wait(); } }
    let h = host("guard", 9, 2008);
    let ks: Vec<_> = (1..4u8).map(|i| ed25519_dalek::SigningKey::from_bytes(&[i + 40; 32])).collect();
    let free = || TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().to_string();
    let line = |k: &ed25519_dalek::SigningKey, a: &str| format!("{}@{a}", zkproto::wire::hex(k.verifying_key().as_bytes()));
    let guards: Vec<_> = ks.iter().map(|k| line(k, &free())).collect();
    // the site is a separate process, since it could not listen on the same address again each time (the old thread lives on)
    let dir = h.dir.join("site");
    std::fs::create_dir(&dir).unwrap();
    std::fs::write(dir.join(".zkp-key"), zkproto::wire::hex(&[9; 32])).unwrap();
    for (f, t) in [("once.txt", "once"), ("vote.txt", "vote taken"), ("open.txt", "everyone"), ("three.txt", "article"), ("vote.zk", POLL), (".zkp", "/three.txt member 3 times\n/once.txt member once\n/vote.txt prove vote.zk once\n")] { std::fs::write(dir.join(f), t).unwrap(); }
    let t = Network::text(1, today(), &[vec![line(&guard::key(&[9; 32]), &free())], guards].concat(), &[]).unwrap();
    let (ag, net, at) = (h.dir.join("net"), Network::parse(&t).unwrap(), free());
    std::fs::write(&ag, &t).unwrap();
    for (i, k) in ks.iter().enumerate() { std::fs::write(h.dir.join(format!("k{i}")), zkproto::wire::hex(&k.to_bytes())).unwrap(); }
    let run = |a: &[&str]| Kill(std::process::Command::new(env!("CARGO_BIN_EXE_zkp")).current_dir(&h.dir).args(a).stdout(std::process::Stdio::null()).stderr(std::process::Stdio::null()).spawn().unwrap());
    let guard = |i: usize| run(&["guard", "net", &format!("k{i}"), &format!("copy{i}")]);
    let list = h.issuer();
    let serve = || { let k = run(&["serve", "site", &at, "--issuer", list.to_str().unwrap(), "--guards", "net"]); let t = std::time::Instant::now(); while std::net::TcpStream::connect(&at).is_err() { assert!(t.elapsed().as_secs() < 60); std::thread::sleep(std::time::Duration::from_millis(50)); } k };
    let id = x25519_dalek::PublicKey::from(&x25519_dalek::StaticSecret::from([9; 32]));
    let url = |p: &str| Url::parse(&format!("zkp://{}@{at}{p}", zkproto::wire::hex(id.as_bytes()))).unwrap();
    let (a, b) = (wallet(5, 1990, 2008), wallet(6, 2015, 2008));
    let mut g: Vec<_> = (0..3).map(|i| Some(guard(i))).collect();
    let site = serve();
    assert_eq!(get(&url("/once.txt"), &a).unwrap(), b"once");
    assert_eq!(why(get(&url("/once.txt"), &a)), "409 ALREADY_ENTERED");
    // with one guard down entries go on; with two down the page is not served but the entry is not used up
    g[0] = None;
    let used = dir.join(".zkp-used");
    let old = std::fs::read(&used).unwrap();
    assert_eq!(get(&url("/once.txt"), &b).unwrap(), b"once");
    g[1] = None;
    let mut v = [wallet(5, 1990, 2008), wallet(5, 1990, 2008)];
    v[0].card.typed = HashMap::from([("choice".into(), 2)]);
    v[1].card.typed = HashMap::from([("choice".into(), 1)]);
    assert_eq!(why(get(&url("/vote.txt"), &v[0])), UNGUARDED);
    let (mut c, file) = (wallet(6, 2015, 2008), h.dir.join("turns"));
    c.card.turns = Some(file.clone());
    assert!(why(get(&url("/three.txt"), &c)).contains("This entry is lost"));
    assert!(std::fs::read_to_string(&file).unwrap().contains(" 1 0\n")); // it is never shown again, otherwise a site could link two visits
    assert_eq!(get(&url("/open.txt"), &a).unwrap(), b"everyone");
    g[1] = Some(guard(1));
    assert_eq!(why(get(&url("/vote.txt"), &v[1])), "409 ALREADY_ENTERED"); // the answer cannot be changed
    let t = std::time::Instant::now();
    loop { match get(&url("/vote.txt"), &v[0]) { Ok(p) => { assert_eq!(p, b"vote taken"); break; } Err(e) => { assert_eq!(e.to_string(), UNGUARDED); assert!(t.elapsed().as_secs() < 60); } } }
    assert_eq!(why(get(&url("/vote.txt"), &v[0])), "409 ALREADY_ENTERED");
    for _ in 0..2 { assert_eq!(get(&url("/three.txt"), &c).unwrap(), b"article"); }
    assert!(why(get(&url("/three.txt"), &c)).contains("all 3 entries"));
    let (three, lines): (Vec<_>, Vec<_>) = zkproto::chain::lines(&used).unwrap().into_iter().partition(|l| l.contains("/three.txt"));
    assert!(three.len() == 2 || three.len() == 3);
    assert!(lines.len() == 3 && lines.iter().all(|l| (l.len() + 1) % guard::PAD == 0)); // a retry does not write a second line; the sizes are equal
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_zkp")).current_dir(&h.dir).args(["answers", "site"]).output().unwrap();
    assert!(String::from_utf8(out.stdout).unwrap().lines().any(|l| l.ends_with("/vote.txt choice=2")));
    // there is no plain text in the copy at a guard
    let kept = std::fs::read(h.dir.join("copy1.copy0.0")).unwrap();
    assert!(!kept.windows(7).any(|w| w == b"once.txt"));
    // an old backup or a deleted log: one-time pages closed, the others open
    drop(site);
    let now = std::fs::read(&used).unwrap();
    for bad in [Some(&old), None] {
        for f in [".zkp-used", ".zkp-used.marks"] { let _ = std::fs::remove_file(dir.join(f)); }
        if let Some(x) = bad { std::fs::write(&used, x).unwrap(); }
        let _site = serve();
        assert_eq!(why(get(&url("/once.txt"), &b)), UNGUARDED);
        assert_eq!(get(&url("/open.txt"), &b).unwrap(), b"everyone");
    }
    // with the log rebuilt from the guards it continues where it left off
    for f in [".zkp-used", ".zkp-used.marks"] { let _ = std::fs::remove_file(dir.join(f)); }
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_zkp")).current_dir(&h.dir).args(["restore-site", "site", "net"]).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert!(std::fs::read(&used).unwrap() == now);
    let _site = serve();
    assert_eq!(why(get(&url("/once.txt"), &b)), "409 ALREADY_ENTERED");
    let mut c = wallet(6, 2015, 2008);
    c.card.typed = HashMap::from([("choice".into(), 1)]);
    assert_eq!(get(&url("/vote.txt"), &c).unwrap(), b"vote taken");
    // another key cannot get the copy
    assert!(restore(&net, &ed25519_dalek::SigningKey::from_bytes(&[77; 32]), &[h.dir.join("x")]).is_err());
}
