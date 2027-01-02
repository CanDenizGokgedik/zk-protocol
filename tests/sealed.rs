//! A sealed job with real TCP relays (the setup is heavy, so a program without a list; the circuit is tested in `seal.rs`, the list in `node.rs`): counting, a cheating opener, a deleted box, a person sending two different votes, a restarted relay.
use ed25519_dalek::{Signer, SigningKey};
use std::{collections::HashMap, net::TcpListener, path::{Path, PathBuf}, sync::OnceLock};
use zkproto::{ballot::{count, Vote}, client::Net, link::Link, lang, node::*, run::{self, Claimed}, seal, setup::Setup, tally::{self, Record}, web::Card, wire::*};

const POLL: &str = "input choice\ntally choice 3\nmark me";
const ALL: [usize; 4] = [0, 1, 2, 3];
fn key(i: usize) -> SigningKey { SigningKey::from_bytes(&[i as u8 + 1; 32]) }
fn public(k: usize) -> String { hex(key(k).verifying_key().as_bytes()) }
struct Dir(PathBuf);
impl Drop for Dir { fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); } }
fn dir(n: &str) -> Dir { let d = std::env::temp_dir().join(format!("zkp-{n}-{}", std::process::id())); let _ = std::fs::remove_dir_all(&d); std::fs::create_dir(&d).unwrap(); Dir(d) }
fn start(net: &Network, d: &Path, i: usize, l: TcpListener) { let (net, log) = (net.clone(), d.join(format!("log{i}"))); std::thread::spawn(move || relay(net, key(i), &log, l).unwrap()); }
fn listen() -> (Vec<TcpListener>, Vec<String>) { let l: Vec<_> = ALL.iter().map(|_| TcpListener::bind("127.0.0.1:0").unwrap()).collect(); let a = l.iter().map(|l| l.local_addr().unwrap().to_string()).collect(); (l, a) }
fn network(d: &Path) -> Network {
    let (ls, at) = listen();
    let t = Network::text(1, 0, &at.iter().enumerate().map(|(i, a)| format!("{}@{a}", public(i))).collect::<Vec<_>>(), &[public(20), public(21)]).unwrap();
    let n = Network { start: zkproto::web::today(), ..Network::parse(&t).unwrap() };
    let deals: String = ALL.iter().map(|i| n.deal(&key(*i)).unwrap().text()).collect();
    let n = n.sealed(&deals).unwrap();
    for (i, l) in ls.into_iter().enumerate() { start(&n, d, i, l); }
    n
}
/// With a copy of the relays' disks, `weeks` weeks later
fn later(net: &Network, d: &Path, up: &[usize], weeks: u64, edit: &dyn Fn(&Path)) -> (Network, PathBuf) { days(net, d, up, 7 * weeks, edit) }
fn days(net: &Network, d: &Path, up: &[usize], days: u64, edit: &dyn Fn(&Path)) -> (Network, PathBuf) {
    let to = d.join(format!("h{days}-{}", rand::random::<u32>()));
    std::fs::create_dir(&to).unwrap();
    for i in ALL { for x in ["", ".votes"] { let f = format!("log{i}{x}"); if d.join(&f).exists() { std::fs::copy(d.join(&f), to.join(&f)).unwrap(); } } }
    edit(&to);
    let (ls, at) = listen();
    let n = dead(&Network { start: net.start - days, at, ..net.clone() }, up);
    for (i, l) in ls.into_iter().enumerate() { if up.contains(&i) { start(&n, &to, i, l); } }
    (n, to)
}
fn dead(net: &Network, up: &[usize]) -> Network { Network { at: net.at.iter().enumerate().map(|(i, a)| if up.contains(&i) { a.clone() } else { format!("127.0.0.1:{}", i + 1) }).collect(), ..net.clone() } }
fn person(sk: u64, say: u64, j: &Job) -> Card { Card { sk: sk.into(), facts: vec![], list: None, typed: HashMap::from([("choice".into(), say)]), allow: Some(j.id.clone()), hits: None, turns: None } }
/// A jointly made key; shared by all tests.
fn made() -> &'static Path {
    static K: OnceLock<PathBuf> = OnceLock::new();
    K.get_or_init(|| {
        // `SETUP=<folder>`: keep the heavy setup between runs (only for repeated trials)
        if let Ok(d) = std::env::var("SETUP") { if Path::new(&d).join("setup.txt").exists() { return d.into(); } }
        let (d, l) = (std::env::temp_dir().join(format!("zkp-seal-{}", std::process::id())), lang::Lang::parse(POLL).unwrap());
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir(&d).unwrap();
        let mut s = Setup::new(&l).unwrap();
        s.add("alice").unwrap();
        s.next().unwrap();
        s.add("alice").unwrap();
        s.save(&d).unwrap();
        d
    })
}
fn open(net: &Network, d: &Path, name: &str, by: usize) -> (Job, Vec<u8>) {
    Job::open(net, &d.join(name), POLL, name, 1, &HashMap::new(), None, Some(made()), Some(&key(by)), Some(9)).unwrap();
    (Job::load(net, &d.join(name)).unwrap(), std::fs::read(d.join(name).join("key.pk")).unwrap())
}
/// Lines of the box without their hashes; can be written back as a file without hashes (v0.98)
fn plain(f: &Path) -> String { zkproto::chain::read(f).unwrap().text.lines().filter(|l| !l.is_empty()).map(|l| format!("{l}\n")).collect() }
fn sum(n: &Network, j: &Job, f: &Path) -> Vec<usize> { let (r, _) = tally::run(n, j, &key(20), f).unwrap(); let c = r.check(n, j).unwrap(); assert_eq!(c, Record::parse(&std::fs::read_to_string(f).unwrap(), j).unwrap().check(n, j).unwrap()); c }
/// A counting step built by hand; `by`: the signer, the round is today's
fn ask(n: &Network, j: &Job, i: usize, verb: &str, set: &str, by: usize, why: &str) -> Msg {
    let (p, permit) = (run::id(&j.vk), j.permit.as_ref().unwrap());
    let round = n.day().saturating_sub((j.until + 1) * WEEK);
    let auth = hex(&key(by).sign(tally::turn_stmt(verb, &tally::open_stmt(&n.id, &p, j.until, j.scope(), set), round).as_bytes()).to_bytes());
    n.call(i, &Msg::new(&format!("{verb} zkp://net/{p}")).with("until", j.until.to_string()).with("scope", fr(j.scope())).with("set", set).with("permit", permit.text()).with("why", why).with("auth", auth)).unwrap()
}
/// Requests a step from the relays in `to` and makes a certificate of the signatures
fn gather(n: &Network, j: &Job, to: &[usize], verb: &str, set: &str, by: usize, why: &str) -> String {
    let c: Vec<_> = to.iter().map(|i| { let a = ask(n, j, *i, verb, set, by, why); format!("{i}={}", a.get("sig").unwrap_or_else(|_| panic!("{verb} {i}: {}", a.head))) }).collect();
    format!("{};{}", n.day() - (j.until + 1) * WEEK, c.join(","))
}
fn boxed(n: &Network, j: &Job, i: usize) -> Vec<Vote> {
    let p = run::id(&j.vk);
    let a = n.call(i, &Msg::new(&format!("RESULTS zkp://net/{p}")).with("until", j.until.to_string())).unwrap();
    a.f.iter().filter(|(k, _)| k.starts_with('r')).map(|(_, v)| Vote::parse(&p, j.until, v).unwrap()).collect()
}
fn set(v: &[&Claimed]) -> String { seal::set_id(&v.iter().map(|c| c.stmt()).collect::<Vec<_>>()) }
/// Shows a relay a vote that is not in its box
fn show(n: &Network, j: &Job, i: usize, v: &Vote, from: usize, by: usize) -> String {
    let round = n.day() - (j.until + 1) * WEEK;
    let auth = hex(&key(by).sign(tally::extra_stmt(&n.id, &v.c, round).as_bytes()).to_bytes());
    n.call(i, &v.c.put(Msg::new(&format!("EXTRA zkp://net/{}", v.c.program))).with("proof", &v.proof).with("seal", &v.seal).with("vk", hex(&j.vk)).with("permit", j.permit.as_ref().unwrap().text()).with("by", from.to_string()).with("sig", &v.sig).with("auth", auth)).unwrap().head
}

#[test]
fn only_the_total_is_opened_and_everyone_can_check_it() {
    let d = dir("total");
    let net = network(&d.0);
    let (j, pk) = open(&net, &d.0, "x", 20);
    let docs: Vec<_> = [(1, 2), (2, 2), (3, 3), (4, 2)].iter().map(|(p, v)| j.join(&net, &person(*p, *v, &j), &pk, *p % 2 == 0).unwrap()).collect();
    // sending again sends the same seal; another choice is refused
    assert_eq!(j.join(&net, &person(1, 2, &j), &pk, true).unwrap().get("data").unwrap(), docs[0].get("data").unwrap());
    assert!(j.join(&net, &person(1, 3, &j), &pk, true).unwrap_err().contains("a different answer"));
    let f = d.0.join("count");
    let early = tally::run(&net, &j, &key(20), &f).err().unwrap();
    assert!(early.contains("still open") && !f.exists() && ask(&net, &j, 0, "PREP", "ab", 20, "-").head == "425 OPEN");
    for up in [&ALL[..], &[0, 1, 2], &[1, 2, 3]] {
        let (n, to) = later(&net, &d.0, up, 2, &|_| ());
        let f = to.join("count.txt");
        assert!(tally::run(&n, &j, &key(21), &f).err().unwrap().contains("the job's opener") && !f.exists());
        assert_eq!(sum(&n, &j, &f), [0, 3, 1]);
        assert_eq!(sum(&n, &j, &f), [0, 3, 1]); // can be repeated
    }
    // the transcript cannot be changed
    let (n, to) = later(&net, &d.0, &ALL, 2, &|_| ());
    let f = to.join("count.txt");
    sum(&n, &j, &f);
    let t = std::fs::read_to_string(&f).unwrap();
    let l: Vec<_> = t.lines().collect();
    let fails = |v: Vec<&str>| { let t = v.iter().map(|l| format!("{l}\n")).collect::<String>(); assert!(Record::parse(&t, &j).and_then(|r| r.check(&net, &j)).is_err(), "{}", t.len()); };
    fails(l.iter().enumerate().filter(|(i, _)| *i != 1).map(|x| *x.1).collect()); // one vote missing
    fails([&l[..2], &l[1..]].concat()); // one vote twice
    fails(l[..l.len() - 2].to_vec()); // two shares
    // a transcript that counts one vote twice is refused even if all relays give valid shares for it
    let mut r = Record::parse(&t, &j).unwrap();
    r.votes.push(r.votes[0].clone());
    let (group, deals) = &**net.seal.as_ref().unwrap();
    let all: Vec<_> = r.votes.iter().map(|v| seal::Sealed::read(&group.keys(3), &v.1.c.data[v.1.c.data.len() - seal::width(3)..]).unwrap()).collect();
    r.parts = ALL.iter().map(|i| seal::Secret::new(&net.id, *i, &key(*i), deals).unwrap().open(&tally::open_stmt(&net.id, &run::id(&j.vk), j.until, j.scope(), &r.set()), &seal::Sealed::sum(3, &all))).collect();
    assert!(r.check(&net, &j).unwrap_err().contains("twice"));
    let other = open(&net, &d.0, "y", 20).0;
    assert!(Record::parse(&t, &other).is_err());
    // the members' certificates are in the count; the choice does not show in the certificate
    let rec = Record::parse(&t, &j).unwrap();
    for m in &docs { let c = run::check(&net.p, m).unwrap(); assert!(rec.votes.iter().any(|v| v.1.c == c) && j.check(&net, m).unwrap().1.is_empty()); }
    // a job that got no votes
    assert_eq!(sum(&n, &other, &to.join("empty")), [0, 0, 0]);
}

#[test]
fn a_cheating_opener_cannot_open_one_vote() {
    let d = dir("cheat");
    let net = network(&d.0);
    let ((j, pk), (trap, _)) = (open(&net, &d.0, "x", 20), open(&net, &d.0, "trap", 20));
    for (p, v) in [(1, 2), (2, 1), (3, 3)] { j.join(&net, &person(p, v, &j), &pk, true).unwrap(); }
    let program = run::id(&j.vk);
    let (n, to) = later(&net, &d.0, &ALL, 2, &|_| ());
    let votes = count(&n, &j).unwrap().docs.iter().map(|m| run::check(&n.p, m).unwrap()).collect::<Vec<_>>();
    // moving the victim's seal with its proof to the opener's own job: while open and after closing
    let box0 = n.call(0, &Msg::new(&format!("RESULTS zkp://net/{program}")).with("until", "1")).unwrap();
    let item: Vec<_> = box0.get("r0000").unwrap().split(';').map(String::from).collect();
    let victim = Claimed::parse(&Msg::new("").with("until", "1").with("nul", &item[0]).with("data", &item[1]), program.clone()).unwrap();
    let mut moved = victim.clone();
    moved.data[0] = trap.scope();
    let msg = |verb: &str, c: &Claimed, permit: &Job| Msg::new(&format!("{verb} zkp://net/{program}")).with("until", "1").with("nul", frs(&c.nul)).with("data", frs(&c.data)).with("vk", hex(&j.vk)).with("proof", &item[2]).with("seal", &item[4]).with("permit", permit.permit.as_ref().unwrap().text());
    assert_eq!(net.call(0, &msg("RUN", &moved, &trap)).unwrap().head, "403 BAD_SEAL");
    assert_eq!(net.call(0, &{ let mut m = msg("RUN", &moved, &trap); m.f.remove("seal"); m }).unwrap().head, "400 MISSING seal");
    let extra = |c: &Claimed, job: &Job, by: usize, relay: usize| msg("EXTRA", c, job).with("by", relay.to_string()).with("sig", hex(&key(relay).sign(c.stmt().as_bytes()).to_bytes())).with("auth", hex(&key(by).sign(tally::extra_stmt(&n.id, c, 0).as_bytes()).to_bytes()));
    assert_eq!(n.call(0, &extra(&moved, &trap, 20, 3)).unwrap().head, "403 BAD_VOTE");
    // extra vote: needs the signatures of the opener and of a relay
    assert_eq!(n.call(0, &extra(&victim, &j, 21, 3)).unwrap().head, "403 NO_PERMIT");
    assert_eq!(n.call(0, &extra(&victim, &j, 20, 3).with("sig", "00")).unwrap().head, "403 BAD_VOTE");
    assert_eq!(net.call(0, &extra(&victim, &j, 20, 3)).unwrap().head, "425 OPEN");
    // sets of a single vote and incomplete sets; every vote in the box must be in the set
    for s in [set(&[&votes[0]]), set(&[&votes[0], &votes[1]]), set(&[])] { for i in ALL { assert_eq!(ask(&n, &j, i, "PREP", &s, 20, "-").head, "409 OTHER_SET"); } }
    // without a certificate a relay cannot be made to drop a vote
    let less = |why: &str| { let c = tally::open_stmt(&n.id, &program, 1, j.scope(), &set(&[&votes[0]])); let drop = votes[1..].iter().map(|c| hex(&<sha2::Sha256 as sha2::Digest>::digest(c.stmt()))).collect::<Vec<_>>().join(",");
        n.call(0, &Msg::new(&format!("PREP zkp://net/{program}")).with("until", "1").with("scope", fr(j.scope())).with("set", set(&[&votes[0]])).with("permit", j.permit.as_ref().unwrap().text()).with("why", why).with("drop", drop).with("auth", hex(&key(20).sign(tally::turn_stmt("PREP", &c, 0).as_bytes()).to_bytes()))).unwrap().head };
    for why in ["-", "0;0=00,1=00,2=00"] { assert_eq!(less(why), "409 OTHER_SET"); }
    let full = set(&votes.iter().collect::<Vec<_>>());
    for v in ["PREP", "LOCK"] { assert_eq!(ask(&n, &j, 0, v, &full, 21, "-").head, "403 NO_PERMIT"); }
    // steps cannot be skipped, a certificate with too few signatures or of another step is refused
    for v in [("LOCK", "403 NOT_PREPARED"), ("OPEN", "403 NOT_DECIDED")] { assert_eq!(ask(&n, &j, 0, v.0, &full, 20, "-").head, v.1); }
    let two = gather(&n, &j, &[0, 1], "PREP", &full, 20, "-");
    assert_eq!(ask(&n, &j, 0, "LOCK", &full, 20, &two).head, "403 NOT_PREPARED");
    let prep = gather(&n, &j, &[0, 1, 2], "PREP", &full, 20, "-");
    assert_eq!(ask(&n, &j, 0, "OPEN", &full, 20, &prep).head, "403 NOT_DECIDED");
    let two = gather(&n, &j, &[0, 1], "LOCK", &full, 20, &prep);
    assert_eq!(ask(&n, &j, 0, "OPEN", &full, 20, &two).head, "403 NOT_DECIDED");
    let lock = gather(&n, &j, &[0, 1, 2], "LOCK", &full, 20, &prep);
    for by in [20, 20, 55] { assert_eq!(ask(&n, &j, 0, "OPEN", &full, by, &lock).head, "200 OK"); } // a decision is final: anyone asks for the share
    // an opened job does not open a second set: nor at a relay whose box was deleted but whose log remains, nor after a restart
    let gone = |p: &Path| { for i in ALL { let f = p.join(format!("log{i}.votes")); let t = plain(&f); let mut one = false; std::fs::write(&f, t.lines().filter(|l| !l.starts_with("V ") || !std::mem::replace(&mut one, true)).map(|l| format!("{l}\n")).collect::<String>()).unwrap(); } };
    let (m, _) = later(&Network { start: net.start, ..n.clone() }, &to, &ALL, 2, &gone);
    let left = count(&m, &j).unwrap().docs.iter().map(|x| run::check(&m.p, x).unwrap()).collect::<Vec<_>>();
    assert_eq!(left.len(), 1);
    let one = set(&[&left[0]]);
    assert_eq!(ask(&m, &j, 0, "PREP", &one, 20, "-").head, "409 ALREADY_OPENED");
    assert_eq!(ask(&m, &j, 1, "PREP", &one, 20, "-").head, "409 ROUND_USED"); // locked but has not given its share
    assert_eq!(ask(&m, &j, 3, "PREP", &one, 20, "-").head, "200 ACK"); // a relay missing both its log and votes: the limit is f
}

/// The opener shows different sets to the relays and then stops halfway; those next in line can neither break the lock nor get stuck. The relays restart every day.
#[test]
fn a_split_or_abandoned_count_is_finished_by_the_next_in_turn() {
    let d = dir("carry");
    let net = network(&d.0);
    let (j, pk) = open(&net, &d.0, "x", 20);
    j.join(&net, &person(1, 1, &j), &pk, true).unwrap();
    for (i, v) in [(0, 1), (1, 2), (2, 1), (3, 3)] { j.join(&dead(&net, &[i]), &person(4, v, &j), &pk, true).unwrap_err(); }
    let base = |n: &Network| Network { start: net.start, ..n.clone() };
    let same = |_: &Path| ();
    // 4 has a different vote at each relay: two separate valid sets can be built
    let (n, to) = days(&net, &d.0, &ALL, 14, &same);
    let common = boxed(&n, &j, 0).into_iter().find(|v| boxed(&n, &j, 1).iter().any(|w| w.c == v.c)).unwrap();
    let own = |i: usize| boxed(&n, &j, i).into_iter().find(|v| v.c != common.c).unwrap();
    let (a0, b1) = (own(0), own(1));
    let (a, b) = (set(&[&common.c, &a0.c]), set(&[&common.c, &b1.c]));
    let give = |n: &Network, i: usize, x: usize, by: usize| { let (v, from) = if x == 0 { (&a0, 0) } else { (&b1, 1) }; if i != from { assert_eq!(show(n, &j, i, v, from, by), "200 OK"); } };
    // day 0: the relays are split; neither side makes a certificate, and they sign no other set that day
    for i in [0, 1] { give(&n, i, 0, 20); }
    for i in [2, 3] { give(&n, i, 1, 20); }
    gather(&n, &j, &[0, 1], "PREP", &a, 20, "-");
    gather(&n, &j, &[2, 3], "PREP", &b, 20, "-");
    ask(&n, &j, 0, "PREP", &b, 20, "-"); // deletes extra votes that do not fit
    give(&n, 0, 1, 20);
    assert_eq!(ask(&n, &j, 0, "PREP", &b, 20, "-").head, "409 ROUND_USED");
    // a relay restarted the same day does not forget its word either
    let (again, _) = days(&base(&n), &to, &ALL, 14, &same);
    give(&again, 0, 1, 20);
    assert_eq!(ask(&again, &j, 0, "PREP", &b, 20, "-").head, "409 ROUND_USED");
    // day 1: a gets prepared, only relay 0 locks. The word holds at a restarted relay too
    let (n, to) = days(&base(&n), &to, &ALL, 15, &same);
    let stale = Network { start: n.start + 1, ..n.clone() }; // yesterday's signatures are refused today
    assert_eq!((show(&stale, &j, 1, &a0, 0, 20), ask(&stale, &j, 1, "PREP", &a, 20, "-").head), ("403 NO_PERMIT".into(), "403 NO_PERMIT".into()));
    for i in [1, 2] { give(&n, i, 0, 20); }
    let pa = gather(&n, &j, &[0, 1, 2], "PREP", &a, 20, "-");
    gather(&n, &j, &[0], "LOCK", &a, 20, &pa);
    // a relay whose clock is set back a day does not sign for the old day again
    let (back, _) = days(&base(&n), &to, &ALL, 14, &same);
    assert_eq!(ask(&back, &j, 0, "PREP", &a, 20, "-").head, "409 OLD_ROUND");
    // day 8: the other opener's turn. The first opener can no longer count; a locked relay does not move to another set
    let (n, to) = days(&base(&n), &to, &ALL, 22, &same);
    assert!(tally::run(&n, &j, &key(20), &to.join("old")).err().unwrap().contains("it is not your turn"));
    assert_eq!((ask(&n, &j, 1, "PREP", &b, 20, "-").head, show(&n, &j, 2, &b1, 1, 20)), ("403 NO_PERMIT".into(), "403 NO_PERMIT".into()));
    for i in [0, 2, 3] { give(&n, i, 1, 21); }
    for why in ["-", &pa] { assert_eq!(ask(&n, &j, 0, "PREP", &b, 21, why).head, "409 LOCKED"); }
    let pb = gather(&n, &j, &[1, 2, 3], "PREP", &b, 21, "-");
    gather(&n, &j, &[2], "LOCK", &b, 21, &pb);
    assert_eq!(ask(&n, &j, 1, "LOCK", &b, 21, &pa).head, "403 NOT_PREPARED");
    // day 9: relay 0's turn. An old certificate does not open a newer lock, a new one opens an old lock
    let (n, to) = days(&base(&n), &to, &ALL, 23, &same);
    ask(&n, &j, 2, "PREP", &a, 0, "-");
    give(&n, 2, 0, 0);
    assert_eq!(ask(&n, &j, 2, "PREP", &a, 0, &pa).head, "409 LOCKED");
    assert_eq!(ask(&n, &j, 1, "LOCK", &b, 0, &pb).head, "403 NOT_PREPARED"); // no lock with another day's certificate
    give(&n, 0, 1, 0);
    assert_eq!(ask(&n, &j, 0, "PREP", &b, 0, &pb).head, "200 ACK");
    // day 10: relay 1 takes over without a file; relay 3 shows a made-up lock. The set of the newest lock is rebuilt with its extra vote
    let (mut n, to) = days(&base(&n), &to, &[0, 1, 2], 24, &same);
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    n.at[3] = l.local_addr().unwrap().to_string();
    let id = n.id.clone();
    std::thread::spawn(move || for s in l.incoming().flatten() {
        let Ok(mut c) = Link::accept(Box::new(s), &id, &key(3)) else { continue };
        let Ok(m) = c.hear() else { continue };
        let _ = c.say(&if m.head.starts_with("STATE") { Msg::new("200 OK").with("round", "99").with("set", "ab").with("cert", "0=00") } else { Msg::new("405 ONLY_RUN") });
    });
    let (rec, _) = tally::run(&n, &j, &key(1), &to.join("s")).unwrap();
    assert_eq!((rec.set(), rec.check(&n, &j).unwrap(), rec.parts.len()), (b.clone(), vec![1, 1, 0], 3));
    // day 11: the decision is final; the next in line finds the same result, and a no longer passes at any honest relay
    let (n, to) = days(&base(&n), &to, &[0, 1, 2], 25, &same);
    for i in [0, 1, 2] { ask(&n, &j, i, "PREP", &a, 2, "-"); give(&n, i, 0, 2); assert_eq!(ask(&n, &j, i, "PREP", &a, 2, &pa).head, "409 ALREADY_OPENED"); }
    let (rec, _) = tally::run(&n, &j, &key(2), &to.join("s2")).unwrap();
    assert_eq!((rec.set(), rec.check(&n, &j).unwrap()), (b, vec![1, 1, 0]));
}

#[test]
fn lost_boxes_and_double_voters_do_not_stop_the_count() {
    let d = dir("lost");
    let net = network(&d.0);
    let (j, pk) = open(&net, &d.0, "x", 20);
    let docs: Vec<_> = [(1, 1), (2, 3), (3, 3)].iter().map(|(p, v)| j.join(&net, &person(*p, *v, &j), &pk, true).unwrap()).collect();
    // 4: sends each relay a different vote; 5: reaches only one relay
    for (i, v) in [(0, 1), (1, 2), (2, 1), (3, 3)] { j.join(&dead(&net, &[i]), &person(4, v, &j), &pk, true).unwrap_err(); }
    j.join(&dead(&net, &[3]), &person(5, 2, &j), &pk, true).unwrap_err();
    let empty = |i: usize| move |p: &Path| std::fs::remove_file(p.join(format!("log{i}.votes"))).unwrap();
    for (up, hide) in [(&ALL[..], None), (&ALL[..], Some(1)), (&[0, 1, 3], None)] {
        let (n, to) = later(&net, &d.0, up, 2, &|p| if let Some(i) = hide { empty(i)(p) });
        assert_eq!(sum(&n, &j, &to.join("s")), if up.len() == 4 { [2, 1, 2] } else { let c = sum(&n, &j, &to.join("s")); assert_eq!((c.iter().sum::<usize>(), c[0] >= 1, c[2] >= 2), (5, true, true)); [c[0], c[1], c[2]] });
        // all gave their share: a conflicting vote stops nobody
        assert_eq!(Record::parse(&std::fs::read_to_string(to.join("s")).unwrap(), &j).unwrap().parts.len(), up.len());
    }
    // a closed box is frozen: even a vote proven to be in time does not enter, otherwise a count whose set is fixed would get stuck at that relay
    let (n, _) = later(&net, &d.0, &ALL, 2, &empty(1));
    let c = run::check(&n.p, &docs[0]).unwrap();
    let got = n.call(0, &Msg::new(&format!("RESULTS zkp://net/{}", c.program)).with("until", "1")).unwrap();
    let item: Vec<_> = got.f.iter().find(|(k, v)| k.starts_with('r') && v.starts_with(&frs(&c.nul))).unwrap().1.split(';').collect();
    let run = Msg::new(&format!("RUN zkp://net/{}", c.program)).with("until", "1").with("nul", item[0]).with("data", item[1]).with("vk", hex(&j.vk)).with("proof", item[2]).with("seal", item[4]).with("permit", j.permit.as_ref().unwrap().text()).with("cert", docs[0].get("cert").unwrap());
    assert_eq!((n.call(1, &run).unwrap().head, n.call(0, &run).unwrap().head), ("410 CLOSED".to_string(), "200 ACK".into()));
    // if a half-signed vote the counter did not see turns up later: once the relay sees the set's certificate it lets go of that vote and gives its share
    let (n, to) = later(&net, &d.0, &ALL, 2, &|_| ());
    let f = to.join("s");
    let (r, _) = tally::run(&dead(&n, &[0, 1, 2]), &j, &key(20), &f).unwrap();
    assert_eq!((r.votes.len(), r.parts.len()), (4, 3));
    let (r, silent) = tally::run(&n, &j, &key(20), &f).unwrap();
    assert_eq!((r.votes.len(), r.parts.len(), silent), (4, 4, vec![]));
    // if only 3 holds a half-signed vote and 0 is silent: n-f cannot be reached without the relay with the half vote
    let days = days(&Network { start: net.start, ..n.clone() }, &to, &[1, 2, 3], 15, &|p| for i in ALL { let f = p.join(format!("log{i}.votes")); let t = plain(&f); std::fs::write(&f, t.lines().filter(|l| !l.starts_with("O ")).map(|l| format!("{l}\n")).collect::<String>()).unwrap(); });
    let (r, silent) = tally::run(&days.0, &j, &key(20), &days.1.join("new")).unwrap();
    assert_eq!((r.votes.len(), r.parts.len(), silent.len(), r.set()), (4, 3, 1, Record::parse(&std::fs::read_to_string(&f).unwrap(), &j).unwrap().set()));
    assert_eq!(r.check(&n, &j).unwrap().iter().sum::<usize>(), 4);
    // the count does not finish with two relays
    assert!(tally::run(&later(&net, &d.0, &[0, 1], 2, &|_| ()).0, &j, &key(20), &to.join("az")).err().unwrap().contains("not enough relays"));
}

#[test]
fn unsafe_sealed_jobs_are_not_opened() {
    let d = dir("insecure");
    let net = network(&d.0);
    let go = |n: &Network, name: &str, src: &str, setup: Option<&Path>| Job::open(n, &d.0.join(name), src, name, 1, &HashMap::new(), None, setup, Some(&key(20)), Some(9)).map(|_| ());
    assert!(go(&net, "a", POLL, None).unwrap_err().contains("must be made jointly"));
    assert!(go(&Network { seal: None, ..net.clone() }, "b", POLL, Some(made())).unwrap_err().contains("joint voting key"));
    assert!(go(&net, "c", "input choice\ntally choice 3", Some(made())).unwrap_err().contains("mark"));
    assert!(go(&Network { openers: vec![], ..net.clone() }, "d", POLL, Some(made())).unwrap_err().contains("opener"));
    let (j, pk) = open(&net, &d.0, "x", 20);
    // a job whose transcript was deleted does not load
    std::fs::remove_file(d.0.join("x/setup.txt")).unwrap();
    assert!(Job::load(&net, &d.0.join("x")).err().unwrap().contains("must be made jointly"));
    // another joint key is another job: nobody seals with the wrong key
    let deals: String = ALL.iter().map(|i| net.deal(&key(*i)).unwrap().text()).collect();
    let other = Network { seal: None, ..net.clone() }.sealed(&deals).unwrap();
    std::fs::create_dir(d.0.join("b")).unwrap();
    let (k, _) = open(&other, &d.0.join("b"), "x", 20);
    assert_ne!(j.id, k.id);
    assert!(k.join(&other, &person(1, 1, &k), &pk, true).unwrap_err().contains("does not match the relay's joint key"));
    // an invalid choice cannot be sent
    assert!(j.join(&net, &person(1, 4, &j), &pk, true).unwrap_err().contains("you do not meet the condition"));
}
