//! Jobs opened on the network: real TCP relays, a crashed relay, double votes, altered certificates and jobs.
use ark_bn254::Fr;
use ed25519_dalek::{Signer, SigningKey};
use std::{collections::HashMap, net::{SocketAddr, TcpListener}, path::{Path, PathBuf}};
use zkproto::{ballot::{count, Ballots, Permit}, client::Net, lang, link::Link, list::List, node::*, setup::Setup, wire::*, web::Card};

const POLL: &str = "secret born\ninput choice\npublic last\nlist members\nmember card(id(me), born)\nassert choice >= 1 and choice <= last\noutput choice\nmark me";
fn key(i: usize) -> SigningKey { SigningKey::from_bytes(&[i as u8 + 1; 32]) }
struct Dir(PathBuf);
impl Drop for Dir { fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); } }
fn dir(n: &str) -> Dir { let d = std::env::temp_dir().join(format!("zkp-node-{n}-{}", std::process::id())); let _ = std::fs::remove_dir_all(&d); std::fs::create_dir(&d).unwrap(); Dir(d) }
/// A network of `n` relays; those in `up` run, the others are unreachable.
fn net(d: &Path, n: usize, f: usize, up: &[usize]) -> Network { guarded(d, n, f, up, &[]) }
fn guarded(d: &Path, n: usize, f: usize, up: &[usize], openers: &[String]) -> Network {
    let ls: Vec<_> = (0..n).map(|_| TcpListener::bind("127.0.0.1:0").unwrap()).collect();
    let at: Vec<SocketAddr> = ls.iter().map(|l| l.local_addr().unwrap()).collect();
    let t = Network::text(f, 0, &at.iter().enumerate().map(|(i, a)| format!("{}@{a}", hex(key(i).verifying_key().as_bytes()))).collect::<Vec<_>>(), openers).unwrap();
    let net = Network { start: zkproto::web::today(), ..Network::parse(&t).unwrap() };
    for (i, l) in ls.into_iter().enumerate() { if up.contains(&i) { start(&net, d, i, l); } }
    net
}
fn start(net: &Network, d: &Path, i: usize, l: TcpListener) { let (net, log) = (net.clone(), d.join(format!("log{i}"))); std::thread::spawn(move || relay(net, key(i), &log, l).unwrap()); }
fn members(v: u64, n: u64) -> List { List::sign(&[77; 32], v, (1..=n).map(|k| lang::card(lang::id(k.into()), &[1990])).collect()) }
fn person(sk: u64, say: u64, j: &Job) -> Card { Card { sk: sk.into(), facts: vec![("born".into(), 1990)], list: Some(members(1, 5)), typed: HashMap::from([("choice".into(), say)]), allow: Some(j.id.clone()), hits: None, turns: None } }
fn open(net: &Network, d: &Path, name: &str) -> (Job, Vec<u8>) {
    Job::open(net, &d.join(name), POLL, name, 2, &HashMap::from([("last".into(), 3.into())]), Some(members(1, 5)), None, None, None).unwrap();
    (Job::load(net, &d.join(name)).unwrap(), std::fs::read(d.join(name).join("key.pk")).unwrap())
}

#[test]
fn a_poll_runs_without_trusting_one_server() {
    let d = dir("vote");
    let net = net(&d.0, 4, 1, &[0, 1, 2]); // one is down
    let (j, pk) = open(&net, &d.0, "books");
    let vote = |sk, say| j.join(&net, &person(sk, say, &j), &pk, true);
    let mut docs = vec![vote(1, 2).unwrap(), vote(2, 2).unwrap(), vote(3, 3).unwrap()];
    docs.push(vote(1, 2).unwrap()); // the same answer can be repeated and counts once
    assert!(vote(1, 3).unwrap_err().contains("a different answer in this job before"));
    assert!(vote(4, 4).unwrap_err().contains("you do not meet the condition"));
    assert!(vote(9, 1).unwrap_err().contains("not on the issuer's list"));
    assert_eq!(j.tally(&net, &docs).unwrap().into_iter().collect::<Vec<_>>(), [("choice=2".to_string(), 2), ("choice=3".to_string(), 1)]);
    // no field of the certificate can be changed, no signatures removed
    let one = &docs[0];
    let data = one.frs("data").unwrap();
    let mut other = data.clone();
    *other.last_mut().unwrap() = 3.into();
    let cert = one.get("cert").unwrap();
    for m in [one.clone().with("data", frs(&other)), one.clone().with("nul", fr(5.into())), one.clone().with("until", "1"), one.clone().with("cert", cert.rsplit_once(',').unwrap().0), one.clone().with("cert", format!("{0},{0},{0}", cert.split(',').next().unwrap()))] { assert!(j.check(&net, &m).is_err()); }
    // relays in a network file take no payment commands
    for c in ["SPEND zkp://net/x", "CLAIM zkp://net/x", "TICK zkp://net/local", "RAN zkp://net/x"] { assert_eq!(net.call(0, &Msg::new(c)).unwrap().head.split(' ').next(), Some("405"), "{c}"); }
    // two relays are not enough
    let few = Network { at: [&net.at[..2], &["127.0.0.1:1".to_string(), "127.0.0.1:1".into()]].concat(), ..net.clone() };
    assert!(j.join(&few, &person(5, 1, &j), &pk, true).unwrap_err().contains("not enough relays"));
}

/// A job with more public values than fit in the chain: relays see only their hash, the values are checked from the job's file.
#[test]
fn a_job_can_have_many_public_values() {
    const P: &str = "secret born\npublic w[60]\ninput choice\nlist u\nmember card(id(me), born)\nassert choice == w[7] or choice == w[60]\nmark me\noutput choice = choice";
    let d = dir("wide");
    let net = net(&d.0, 4, 1, &[0, 1, 2, 3]);
    let w: HashMap<String, Fr> = (1..=60).map(|i| (format!("w_{i}"), Fr::from(1000 + i as u64))).collect();
    Job::open(&net, &d.0.join("g"), P, "g", 2, &w, Some(members(1, 5)), None, None, None).unwrap();
    let j = Job::load(&net, &d.0.join("g")).unwrap();
    let pk = std::fs::read(d.0.join("g").join("key.pk")).unwrap();
    assert!(j.describe().contains("(w = 1001, 1002,"));
    let docs = [(1, 1007), (2, 1060), (3, 1060)].map(|(sk, say)| j.join(&net, &person(sk, say, &j), &pk, true).unwrap());
    assert!(j.join(&net, &person(4, 1008, &j), &pk, true).unwrap_err().contains("you do not meet the condition"));
    assert_eq!(j.tally(&net, &docs).unwrap().into_values().collect::<Vec<_>>(), [1, 2]);
    assert!(docs[0].frs("data").unwrap().len() == 5);
    // if a single value in the file changes it is another job
    let p = d.0.join("g").join("job.txt");
    let t = std::fs::read_to_string(&p).unwrap();
    std::fs::write(&p, t.replace(&fr(1031.into()), &fr(9.into()))).unwrap();
    let x = Job::load(&net, &d.0.join("g"));
    assert!(x.map_or(true, |x| x.id != j.id && x.check(&net, &docs[0]).is_err()));
}

#[test]
fn jobs_cannot_be_mixed_or_altered() {
    let d = dir("job");
    let net = net(&d.0, 4, 1, &[0, 1, 2, 3]);
    let ((a, pa), (b, pb)) = (open(&net, &d.0, "a"), open(&net, &d.0, "b"));
    let (x, y) = (a.join(&net, &person(1, 2, &a), &pa, true).unwrap(), b.join(&net, &person(1, 2, &b), &pb, true).unwrap());
    assert_ne!(x.get("nul"), y.get("nul")); // the same person is not recognised across two jobs
    assert!(a.check(&net, &y).is_err() && b.check(&net, &x).is_err() && a.check(&net, &x).is_ok());
    // the consent code is bound to the whole job
    assert!(b.join(&net, &person(1, 2, &a), &pb, true).unwrap_err().contains("not consented"));
    let edit = |f: &str, from: &str, to: &str| { let p = d.0.join("a").join(f); let t = std::fs::read_to_string(&p).unwrap(); assert!(t.contains(from)); std::fs::write(&p, t.replace(from, to)).unwrap(); let j = Job::load(&net, &d.0.join("a")); std::fs::write(&p, t).unwrap(); j };
    for (f, from, to) in [("job.txt", "name: a", "name: c"), ("job.txt", "until: 2", "until: 3"), ("program.zk", "choice >= 1", "choice >= 0")] {
        let j = edit(f, from, to).unwrap();
        assert!(j.id != a.id && j.check(&net, &x).is_err(), "{f}");
    }
    assert!(edit("list.txt", "zkp-list-v1", "zkp-list-v2").is_err());
    assert!(a.join(&net, &person(2, 1, &a), &pb, true).unwrap_err().contains("not for this job"));
    // another issuer's list, and a card without a list
    let c = person(2, 1, &a);
    assert!(a.join(&net, &Card { list: Some(List::sign(&[78; 32], 1, vec![])), ..c.clone() }, &pa, true).is_err() && a.join(&net, &Card { list: None, ..c }, &pa, true).is_err());
}

#[test]
fn a_restarted_relay_remembers_votes() {
    let d = dir("open");
    let net = net(&d.0, 4, 1, &[0, 1, 2]);
    let (j, pk) = open(&net, &d.0, "x");
    j.join(&net, &person(1, 2, &j), &pk, true).unwrap();
    // new processes with the same logs at new addresses
    let mut later = net.clone();
    for i in 0..3 { let l = TcpListener::bind("127.0.0.1:0").unwrap(); later.at[i] = l.local_addr().unwrap().to_string(); std::fs::copy(d.0.join(format!("log{i}")), d.0.join(format!("new{i}"))).unwrap(); let (n, log) = (net.clone(), d.0.join(format!("new{i}"))); std::thread::spawn(move || relay(n, key(i), &log, l).unwrap()); }
    assert!(j.join(&later, &person(1, 3, &j), &pk, true).unwrap_err().contains("in this job before"));
    j.join(&later, &person(1, 2, &j), &pk, true).unwrap();
}

#[test]
fn bad_network_files_are_refused() {
    let r = |i: usize| format!("{}@h:{i}", hex(key(i).verifying_key().as_bytes()));
    let v: Vec<_> = (0..4).map(r).collect();
    assert!(Network::text(1, 0, &v, &[]).is_ok());
    assert!(Network::text(1, 0, &v[..3], &[]).is_err() && Network::text(usize::MAX / 8, 0, &v, &[]).is_err());
    assert!(Network::text(1, 0, &[v[0].clone(), v[1].clone(), v[2].clone(), v[2].replace("h:2", "h:9")], &[]).is_err()); // the same key does not count as two relays
    for t in ["", "x", "zkp-net-v1 1 3\n", "zkp-net-v2 0 1 0\n", "zkp-net-v1 0 1 0\nab@h:1\n", "zkp-net-v1 1 2 0\n", "zkp-net-v1 18446744073709551615 1 0\n"] { assert!(Network::parse(t).is_err(), "{t}"); }
}

const SMALL: &str = "secret a\npublic b\nassert a * a == b\noutput y = a + 1\nmark me";
/// Three people make the key; the proof is accepted on the network. Every change to the transcript, the points or the order is caught.
#[test]
fn a_key_made_together_works_and_cannot_be_tampered_with() {
    let d = dir("setup");
    let l = lang::Lang::parse(SMALL).unwrap();
    let k = d.0.join("k");
    std::fs::create_dir(&k).unwrap();
    let mut s = Setup::new(&l).unwrap();
    assert!(s.next().is_err() && s.done().is_err()); // it does not finish without participants
    s.save(&k).unwrap();
    let step = |name: &str| { let mut s = Setup::load(&l, &k).unwrap(); let r = s.add(name).unwrap(); s.save(&k).unwrap(); r.receipt() };
    let first: Vec<_> = ["alice", "can", "eve"].map(step).into();
    let early = std::fs::read_to_string(k.join("setup.txt")).unwrap();
    let mut s = Setup::load(&l, &k).unwrap();
    s.next().unwrap();
    assert!(s.next().is_err() && s.done().is_err());
    s.save(&k).unwrap();
    let half = std::fs::read(k.join("key.pk")).unwrap();
    let net = net(&d.0, 4, 1, &[0, 1, 2]);
    let open = |n: &str| Job::open(&net, &d.0.join(n), SMALL, n, 1, &HashMap::from([("b".into(), 49.into())]), None, Some(&k), None, None);
    assert!(open("early").is_err()); // nobody took part in phase 2: delta is known
    for n in ["alice", "can"] { step(n); }
    let s = Setup::load(&l, &k).unwrap();
    assert_eq!((s.both(), s.one.iter().map(|x| x.receipt()).collect::<Vec<_>>()), (vec!["alice".to_string(), "can".into()], first));
    let j = open("job").unwrap();
    assert_eq!(Job::load(&net, &d.0.join("job")).unwrap().id, j.id);
    let c = Card { sk: 5.into(), facts: vec![("a".into(), 7)], list: None, typed: HashMap::new(), allow: Some(j.id.clone()), hits: None, turns: None };
    let doc = j.join(&net, &c, &std::fs::read(d.0.join("job/key.pk")).unwrap(), true).unwrap();
    assert_eq!(j.tally(&net, &[doc]).unwrap().into_iter().next().unwrap(), ("y=8".to_string(), 1));
    assert_eq!(j.audit(&d.0.join("job")).unwrap().two.len(), 2);
    // another program's transcript, a job made by one person alone
    assert!(Setup::load(&lang::Lang::parse(&SMALL.replace("a + 1", "a + 2")).unwrap(), &k).is_err());
    let alone = Job::open(&net, &d.0.join("one"), SMALL, "one", 1, &HashMap::from([("b".into(), 49.into())]), None, None, None, None).unwrap();
    assert!(alone.audit(&d.0.join("job")).is_err());
    // putting someone else's correct transcript in a job made alone does not silence the warning: the job does not open
    assert!(alone.makers.is_none() && alone.describe().contains("WARNING"));
    for n in ["setup.txt", "powers.bin"] { std::fs::copy(k.join(n), d.0.join("one").join(n)).unwrap(); }
    assert!(Job::load(&net, &d.0.join("one")).is_err());
    std::fs::copy(k.join("key.pk"), d.0.join("one/key.pk")).unwrap();
    assert!(Job::load(&net, &d.0.join("one")).err().unwrap().contains("not for this job's key"));
    let good = Job::load(&net, &d.0.join("job")).unwrap();
    assert_eq!(good.makers.as_deref(), Some(&["alice".to_string(), "can".into(), "eve (phase 1 only)".into()][..]));
    assert!(!good.describe().contains("WARNING"));
    // changes to the transcript: a name, a deleted line, order, repetition, going back, a damaged line
    let t = std::fs::read_to_string(k.join("setup.txt")).unwrap();
    let v: Vec<&str> = t.lines().collect();
    let with = |x: Vec<&str>| { std::fs::write(k.join("setup.txt"), x.join("\n") + "\n").unwrap(); let r = Setup::load(&l, &k).map(|_| ()); std::fs::write(k.join("setup.txt"), &t).unwrap(); r };
    assert!(with(v.clone()).is_ok());
    for i in 1..v.len() { let mut x = v.clone(); x.remove(i); assert!(with(x).is_err(), "{i} deleted"); let mut x = v.clone(); x.insert(i, v[i]); assert!(with(x).is_err(), "{i} repeated"); }
    for i in 1..v.len() - 1 { let mut x = v.clone(); x.swap(i, i + 1); assert!(with(x).is_err(), "{i} swapped"); }
    let renamed = v[1].replacen(&hex(b"alice"), &hex(b"victor"), 1);
    let (cut, long) = (&v[2][..v[2].len() - 2], format!("{} 00", v[2]));
    for bad in [&renamed[..], cut, &long, "1 61 00 00", "3 x", "", "1"] { let mut x = v.clone(); x[1] = bad; assert!(with(x).is_err(), "{bad}"); }
    // changes to the files: the key from before phase 2, rolling back the transcript, a single flipped bit, truncation
    let file = |n: &str, b: &[u8]| { let old = std::fs::read(k.join(n)).unwrap(); std::fs::write(k.join(n), b).unwrap(); let r = Setup::load(&l, &k).is_ok(); std::fs::write(k.join(n), old).unwrap(); r };
    assert!(!file("key.pk", &half), "the key from before phase 2");
    // rolling the transcript back to phase 1 is a consistent but unfinished setup: no job can be opened, phase 2 receipts are not found
    std::fs::write(k.join("setup.txt"), &early).unwrap();
    let back = Setup::load(&l, &k).unwrap();
    // attack: replacing the points with those of another setup with known secrets, without touching the transcript
    let evil = d.0.join("cheat");
    std::fs::create_dir(&evil).unwrap();
    let mut e = Setup::new(&l).unwrap();
    e.add("alice").unwrap();
    e.save(&evil).unwrap();
    assert!(Setup::load(&l, &evil).is_ok() && !file("powers.bin", &std::fs::read(evil.join("powers.bin")).unwrap()));
    assert!(back.done().is_err() && back.two.is_empty() && back.both().is_empty() && open("resync").is_err());
    std::fs::write(k.join("setup.txt"), &t).unwrap();
    // valid points in the wrong place: the last two points swap, delta matches
    let mut x = std::fs::read(k.join("key.pk")).unwrap();
    let end = x.len();
    let (p, q) = (x[end - 128..end - 64].to_vec(), x[end - 64..].to_vec());
    assert_ne!(p, q);
    x[end - 128..end - 64].copy_from_slice(&q);
    x[end - 64..].copy_from_slice(&p);
    assert!(!file("key.pk", &x));
    for n in ["key.pk", "powers.bin"] { let b = std::fs::read(k.join(n)).unwrap(); assert!(file(n, &b) && !file(n, &b[..b.len() - 1])); for at in [5, b.len() / 2, b.len() - 70] { let mut x = b.clone(); x[at] ^= 1; assert!(!file(n, &x), "{n} {at}"); } }
}

/// The line between client and relays: records every byte that passes and, if asked, corrupts byte number `flip` from the client.
#[derive(Clone)]
struct Tap { at: String, seen: std::sync::Arc<std::sync::Mutex<Vec<(Vec<u8>, Vec<u8>)>>> }
fn tap(to: String, flip: Option<usize>) -> Tap {
    use std::io::{Read, Write};
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let t = Tap { at: l.local_addr().unwrap().to_string(), seen: Default::default() };
    let seen = t.seen.clone();
    std::thread::spawn(move || for a in l.incoming().flatten() {
        let (to, seen) = (to.clone(), seen.clone());
        std::thread::spawn(move || {
            let Ok(b) = std::net::TcpStream::connect(to) else { return };
            let k = { let mut s = seen.lock().unwrap(); s.push(Default::default()); s.len() - 1 };
            let pump = |mut x: std::net::TcpStream, mut y: std::net::TcpStream, up: bool| {
                let (mut b, mut n) = ([0; 9000], 0);
                while let Ok(c @ 1..) = x.read(&mut b) {
                    if let Some(f) = flip.filter(|f| up && (n..n + c).contains(f)) { b[f - n] ^= 1; }
                    n += c;
                    let mut s = seen.lock().unwrap();
                    if up { s[k].0.extend(&b[..c]) } else { s[k].1.extend(&b[..c]) }
                    drop(s);
                    if y.write_all(&b[..c]).is_err() { break; }
                }
                let _ = y.shutdown(std::net::Shutdown::Write);
            };
            let (a2, b2) = (a.try_clone().unwrap(), b.try_clone().unwrap());
            std::thread::scope(|s| { s.spawn(|| pump(a, b, true)); pump(b2, a2, false); });
        });
    });
    t
}
fn tapped(net: &Network, flip: Option<usize>) -> (Network, Vec<Tap>) { let t: Vec<_> = net.at.iter().map(|a| tap(a.clone(), flip)).collect(); (Network { at: t.iter().map(|t| t.at.clone()).collect(), ..net.clone() }, t) }
fn has(b: &[u8], x: &str) -> bool { b.windows(x.len()).any(|w| w == x.as_bytes()) }

/// A listener learns the vote and the result from neither content nor size; only one relay touches the client and it does not see the vote.
#[test]
fn a_vote_is_hidden_from_the_wire_and_split_between_relays() {
    let d = dir("hat");
    let net = net(&d.0, 4, 1, &[0, 1, 2, 3]);
    let (j, pk) = open(&net, &d.0, "x");
    let shape = |t: &[Tap]| t.iter().map(|t| { let mut v: Vec<_> = t.seen.lock().unwrap().iter().map(|(a, b)| (a.len(), b.len())).collect(); v.sort(); v }).collect::<Vec<_>>();
    // direct: connects to every relay, the content is still closed; a vote and a refusal cannot be told apart by size
    let mut sizes = vec![];
    for (sk, say, ok) in [(1, 1, true), (2, 3, true), (1, 2, false)] {
        let (way, t) = tapped(&net, None);
        assert_eq!(j.join(&way, &person(sk, say, &j), &pk, true).is_ok(), ok);
        for t in &t { for (a, b) in t.seen.lock().unwrap().iter() { for x in ["RUN", "zkp://", "nul", "ALREADY", "sig"] { assert!(!has(a, x) && !has(b, x), "{x}"); } } }
        sizes.push(shape(&t));
    }
    assert!(sizes[0].iter().all(|v| v.len() == 1) && sizes[0] == sizes[1] && sizes[1] == sizes[2]);
    // through the entry: connects to a single relay, always the same; its approval is not in the certificate
    let mut entries = std::collections::HashSet::new();
    let mut sizes = vec![];
    for (sk, say, ok) in [(3, 1, true), (3, 1, true), (3, 2, false), (4, 1, true), (5, 1, true)] {
        let (way, t) = tapped(&net, None);
        let r = j.join(&way, &person(sk, say, &j), &pk, false);
        assert_eq!(r.is_ok(), ok);
        let entry = Hidden::new(&way, sk.into()).unwrap().entry;
        assert!((0..4).all(|i| t[i].seen.lock().unwrap().is_empty() == (i != entry)));
        if let Ok(m) = r { j.check(&net, &m).unwrap(); assert!(!m.get("cert").unwrap().split(',').any(|c| c.starts_with(&format!("{entry}=")))); }
        entries.insert((sk, entry));
        let mut s = shape(&t).swap_remove(entry);
        s.retain(|x| x.0 > 100); // apart from probes that shake hands and close
        sizes.push(s);
    }
    assert_eq!(entries.len(), 3); // the same person always uses the same entry
    assert!(sizes[0].len() == 3 && sizes.iter().all(|s| *s == sizes[0]));
    // the entry cannot open the messages it carries: these votes are not in its log
    let (sk, entry) = *entries.iter().next().unwrap();
    let doc = j.join(&net, &person(sk, 1, &j), &pk, false).unwrap();
    // the box holds the mark itself, the log its hash
    let mark = hex(&zkproto::run::check(&net.p, &doc).unwrap().marks()[0]);
    let found = |f: String, x: &str| has(&std::fs::read(d.0.join(f)).unwrap(), x);
    let logged = |i: usize| { let (a, b) = (found(format!("log{i}.votes"), doc.get("nul").unwrap()), found(format!("log{i}"), &mark)); assert_eq!(a, b); a };
    assert!((0..4).all(|i| logged(i) == (i != entry)));
}

#[test]
fn an_impostor_or_a_changed_byte_gets_nothing() {
    let d = dir("middle");
    let net = net(&d.0, 4, 1, &[0, 1, 2, 3]);
    let m = Msg::new("TICK zkp://net/x");
    assert_eq!(net.call(0, &m).unwrap().head, "405 ONLY_RUN");
    // the address leads to another relay: the key does not match, the request is never sent
    let (way, t) = tapped(&Network { at: vec![net.at[1].clone(), net.at[0].clone(), net.at[2].clone(), net.at[3].clone()], ..net.clone() }, None);
    assert!(way.call(0, &m).is_none() && way.call(2, &m).is_some());
    assert_eq!(t[0].seen.lock().unwrap()[0].0.len(), 36);
    // a relay of another network is refused even with the same key
    assert!(Network { id: "00".into(), ..net.clone() }.call(0, &m).is_none());
    // every corrupted byte drops the connection: E, length, encrypted request
    for f in [5, 38, 60, 2000] { let (way, _) = tapped(&net, Some(f)); assert!(way.call(0, &m).is_none(), "{f}"); }
    // when a recorded conversation is replayed the relay does not answer
    let (way, t) = tapped(&net, None);
    way.call(0, &m).unwrap();
    let old = t[0].seen.lock().unwrap()[0].0.clone();
    use std::io::{Read, Write};
    let mut s = std::net::TcpStream::connect(&net.at[0]).unwrap();
    s.write_all(&old).unwrap();
    let mut b = vec![];
    let _ = s.read_to_end(&mut b);
    assert_eq!(b.len(), 100); // only a new handshake
    // a relay carries only to the others in the network
    let via = |to: &str| { let mut l = Link::dial(Box::new(std::net::TcpStream::connect(&net.at[0]).unwrap()), &net.id, &net.p.keys[0]).unwrap(); l.say(&Msg::new(&format!("VIA {to}"))).unwrap(); l.hear().unwrap().head };
    for x in ["0", "4", "-1", "", "127.0.0.1:22", "99999999999999999999"] { assert_eq!(via(x), "502 NO_ROUTE", "{x}"); }
    assert_eq!(via("1"), "200 OK");
}

/// A ready connection: a request opens no new connection; each is used once; a dropped or stale one is replaced.
#[test]
fn a_warm_link_carries_one_request_and_is_replaced_when_lost() {
    let d = dir("warm");
    let net = net(&d.0, 4, 1, &[0, 1, 2]);
    let m = Msg::new("TICK zkp://net/x");
    let (way, t) = tapped(&Network { at: net.at[..3].to_vec(), ..net.clone() }, None);
    let way = Network { at: [way.at, vec![net.at[3].clone()]].concat(), ..net.clone() };
    let up = |i: usize| t[i].seen.lock().unwrap().iter().map(|x| x.0.len()).collect::<Vec<_>>();
    let mut w = Warm::new(4, |i| way.link(i));
    let ok = |w: &Warm, i| w.call(i, &m).unwrap().head == "405 ONLY_RUN";
    w.warm(&[0, 1, 3]);
    assert_eq!((up(0), up(2)), (vec![36], vec![])); // only the handshake; no request yet
    assert!(ok(&w, 0) && up(0).len() == 1 && up(0)[0] > 4096);
    assert!(ok(&w, 0) && up(0).len() == 2); // the second request on a separate connection
    assert!(ok(&w, 2) && up(2).len() == 1); // one that was not warmed up works too
    assert!(w.call(3, &m).is_none()); // a relay that is down
    w.age = std::time::Duration::ZERO;
    assert!(ok(&w, 1) && up(1).len() == 2 && up(1)[0] == 36); // a stale one is not used
    // the relay drops an idle one to make room
    let ls: Vec<_> = (0..4).map(|_| TcpListener::bind("127.0.0.1:0").unwrap()).collect();
    let small = Network { at: ls.iter().map(|l| l.local_addr().unwrap().to_string()).collect(), ..net.clone() };
    for (i, l) in ls.into_iter().enumerate() { if i > 0 { let e = d.0.join("other"); let _ = std::fs::create_dir(&e); start(&small, &e, i, l); continue; } let (n, log) = (small.clone(), d.0.join(format!("narrow{i}"))); std::thread::spawn(move || relay_with(n, key(i), &log, l, zkproto::door::Limits { busy: 1, ..Default::default() }).unwrap()); }
    let w = Warm::new(4, |i| small.link(i));
    w.warm(&[0]);
    // the other relays' number connections compete for the single place too: whoever is dropped retries
    let late = || { let mut l = small.link(0).ok()?; l.say(&m).ok()?; l.hear().ok() };
    assert!((0..100).any(|_| late().is_some() || { std::thread::sleep(std::time::Duration::from_millis(20)); false }));
    assert!(ok(&w, 0));
}

/// When joining, connections open while the proof is computed: the time of the proof lies between handshake and request. If they opened later the request would follow at once.
#[test]
fn joining_connects_while_the_proof_is_computed() {
    use std::{io::{Read, Write}, sync::{Arc, Mutex}, time::{Duration, Instant}};
    let d = dir("early");
    let net = net(&d.0, 4, 1, &[0, 1, 2, 3]);
    let (j, pk) = open(&net, &d.0, "x");
    let gaps: Arc<Mutex<Vec<Duration>>> = Default::default();
    let way = Network { at: net.at.iter().map(|to| {
        let (l, to, gaps) = (TcpListener::bind("127.0.0.1:0").unwrap(), to.clone(), gaps.clone());
        let at = l.local_addr().unwrap().to_string();
        std::thread::spawn(move || for mut a in l.incoming().flatten() {
            let (mut b, gaps) = (std::net::TcpStream::connect(&to).unwrap(), gaps.clone());
            let (mut a2, mut b2) = (a.try_clone().unwrap(), b.try_clone().unwrap());
            std::thread::spawn(move || { let _ = std::io::copy(&mut b2, &mut a2); let _ = a2.shutdown(std::net::Shutdown::Both); });
            std::thread::spawn(move || {
                let mut hello = [0; 36];
                a.read_exact(&mut hello).unwrap();
                b.write_all(&hello).unwrap();
                let (t, mut x) = (Instant::now(), [0; 9000]);
                let mut first = true;
                while let Ok(n @ 1..) = a.read(&mut x) {
                    if first { gaps.lock().unwrap().push(t.elapsed()); first = false; }
                    if b.write_all(&x[..n]).is_err() { break; }
                }
            });
        });
        at
    }).collect(), ..net.clone() };
    j.join(&way, &person(1, 2, &j), &pk, true).unwrap();
    let g = gaps.lock().unwrap();
    assert!(g.len() == 4 && g.iter().all(|x| *x > Duration::from_millis(50)), "{g:?}");
    println!("wait {g:?}");
}

/// The entry does not approve: with n=4 the other three are needed. If one is down the client does not connect directly by itself but asks the user.
#[test]
fn hiding_is_never_dropped_silently() {
    let d = dir("down");
    let net = net(&d.0, 4, 1, &[0, 1, 2]);
    let (j, pk) = open(&net, &d.0, "x");
    let (way, t) = tapped(&net, None);
    assert!(j.join(&way, &person(1, 1, &j), &pk, false).unwrap_err().contains("--direct"));
    assert_eq!(t[..3].iter().filter(|t| !t.seen.lock().unwrap().is_empty()).count(), 1);
    j.join(&net, &person(1, 1, &j), &pk, true).unwrap();
    // for other answers the reason is clear, --direct is not suggested
    assert!(!j.join(&way, &person(1, 2, &j), &pk, false).unwrap_err().contains("--direct"));
}

/// Relays reopened with the same logs `weeks` weeks later. `edit` touches the logs before opening.
fn later(net: &Network, d: &Path, up: &[usize], weeks: u64, edit: &dyn Fn(&Path)) -> Network {
    let to = d.join(format!("week{weeks}-{}", rand::random::<u32>()));
    std::fs::create_dir(&to).unwrap();
    for i in 0..4 { for x in ["", ".votes"] { let f = format!("log{i}{x}"); if d.join(&f).exists() { std::fs::copy(d.join(&f), to.join(&f)).unwrap(); } } }
    edit(&to);
    let ls: Vec<_> = (0..4).map(|_| TcpListener::bind("127.0.0.1:0").unwrap()).collect();
    let n = Network { start: net.start - 7 * weeks, at: ls.iter().map(|l| l.local_addr().unwrap().to_string()).collect(), ..net.clone() };
    for (i, l) in ls.into_iter().enumerate() { if up.contains(&i) { start(&n, &to, i, l); } }
    n
}
fn dead(net: &Network, up: &[usize]) -> Network { Network { at: net.at.iter().enumerate().map(|(i, a)| if up.contains(&i) { a.clone() } else { format!("127.0.0.1:{}", i + 1) }).collect(), ..net.clone() } }
const ALL: [usize; 4] = [0, 1, 2, 3];

#[test]
fn anyone_can_count_after_closing_and_a_relay_cannot_hide_votes() {
    let d = dir("box");
    let net = net(&d.0, 4, 1, &ALL);
    let ((j, pk), (other, po)) = (open(&net, &d.0, "x"), open(&net, &d.0, "y"));
    j.join(&net, &person(1, 2, &j), &pk, false).unwrap();
    j.join(&net, &person(2, 2, &j), &pk, true).unwrap();
    j.join(&net, &person(3, 3, &j), &pk, false).unwrap();
    other.join(&net, &person(1, 1, &other), &po, true).unwrap();
    // nobody sees interim results while it is open
    assert!(count(&net, &j).err().unwrap().contains("still open"));
    let same = |n: &Network| { let c = count(n, &j).unwrap(); assert_eq!((j.tally(n, &c.docs).unwrap().into_iter().collect::<Vec<_>>(), c.half), (vec![("choice=2".to_string(), 2), ("choice=3".into(), 1)], 0)); c };
    assert!(count(&later(&net, &d.0, &ALL, 2, &|_| ()), &j).is_err()); // week until is open too
    let n = later(&net, &d.0, &ALL, 3, &|_| ());
    assert!(same(&n).silent.is_empty());
    // no new votes after closing; the certificate of an old vote can still be obtained
    assert!(j.join(&n, &person(4, 1, &j), &pk, true).unwrap_err().contains("the job has closed"));
    j.join(&n, &person(1, 2, &j), &pk, true).unwrap();
    // f=1 relay empties its box: all votes are still counted, missing signatures are completed
    let empty = |hide: usize| move |p: &Path| std::fs::remove_file(p.join(format!("log{hide}.votes"))).unwrap();
    for hide in ALL { assert!(same(&later(&net, &d.0, &ALL, 3, &empty(hide))).silent.is_empty()); }
    // beyond the limit: one hides, one is down. A vote that cannot be counted is still reported, not lost silently
    for hide in 0..3 { let c = count(&later(&net, &d.0, &[0, 1, 2], 3, &empty(hide)), &j).unwrap(); assert_eq!((c.docs.len() + c.half, c.silent.len()), (3, 1)); }
    // if two relays do not answer there is no count
    assert!(count(&later(&net, &d.0, &[0, 1], 3, &|_| ()), &j).err().unwrap().contains("not enough relays answered"));
    // the last retention week and after: it does not say "0 votes"
    same(&later(&net, &d.0, &ALL, 10, &|_| ()));
    assert!(count(&later(&net, &d.0, &ALL, 11, &|_| ()), &j).err().unwrap().contains("retention period"));
}

#[test]
fn unfinished_forged_and_late_votes() {
    let d = dir("half");
    let net = net(&d.0, 4, 1, &ALL);
    let (j, pk) = open(&net, &d.0, "x");
    let doc = j.join(&net, &person(1, 2, &j), &pk, true).unwrap();
    // one reached two relays, the other a single one; neither got a certificate
    assert!(j.join(&dead(&net, &[0, 1]), &person(2, 1, &j), &pk, true).is_err());
    assert!(j.join(&dead(&net, &[3]), &person(3, 3, &j), &pk, true).is_err());
    let n = later(&net, &d.0, &ALL, 3, &|_| ());
    let c = count(&n, &j).unwrap();
    // the first was seen in time by at least one honest relay: it is completed. The second is not counted but reported
    assert_eq!((c.docs.len(), c.half), (2, 1));
    // f signatures do not get a late vote accepted
    let vote = |n: &Network, sigs: &[usize]| {
        let cl = zkproto::run::Claimed { program: doc.get("program").unwrap().into(), until: 2, nul: vec![77.into()], data: doc.frs("data").unwrap(), once: vec![] };
        let cert = sigs.iter().map(|i| format!("{i}={}", hex(&key(*i).sign(cl.stmt().as_bytes()).to_bytes()))).collect::<Vec<_>>().join(",");
        n.call(0, &Msg::new(&format!("RUN zkp://net/{}", cl.program)).with("until", "2").with("nul", frs(&cl.nul)).with("data", frs(&cl.data)).with("vk", hex(&j.vk)).with("proof", "00").with("cert", cert)).unwrap().head
    };
    assert_eq!((vote(&n, &[]), vote(&n, &[1]), vote(&n, &[1, 1])), ("410 CLOSED".into(), "410 CLOSED".into(), "410 CLOSED".into()));
    assert!(!vote(&n, &[1, 2]).starts_with("200") && !vote(&n, &[1, 2]).starts_with("410")); // the proof is still checked
    // a malicious relay adds a made-up vote with its own signature: not counted, and not shown as a half vote
    let fake = |p: &Path, signer: usize| {
        let b = Ballots::open(&p.join("log0.votes"), 0, 0).unwrap();
        for k in 0..50u64 { let cl = zkproto::run::Claimed { program: doc.get("program").unwrap().into(), until: 2, nul: vec![(1000 + k).into()], data: doc.frs("data").unwrap(), once: vec![] }; b.add(&cl, &hex(&j.vk), &"00".repeat(128), &hex(&key(signer).sign(cl.stmt().as_bytes()).to_bytes()), "-", None, 0).unwrap(); }
    };
    let c = count(&later(&net, &d.0, &ALL, 3, &|p| fake(p, 0)), &j).unwrap();
    assert_eq!((c.docs.len(), c.half, c.silent.len()), (2, 1, 0));
    // a signature in someone else's name: the relay counts as not having answered
    let c = count(&later(&net, &d.0, &ALL, 3, &|p| fake(p, 1)), &j).unwrap();
    // (the half vote keeps its single honest signature, and that is reported)
    assert_eq!((c.docs.len(), c.half, c.silent.len(), c.silent[0].0), (1, 2, 1, 0));
}

#[test]
fn the_ballot_box_survives_a_torn_write_and_pages_completely() {
    let d = dir("page");
    let f = d.0.join("v");
    let b = Ballots::open(&f, 0, 0).unwrap();
    let cl = |k: u64| zkproto::run::Claimed { program: "ab".into(), until: 2 + k % 2, nul: vec![k.into()], data: vec![k.into(); 20], once: vec![] };
    for k in 0..200 { b.add(&cl(k), "cd", "ee", "ff", "-", None, 0).unwrap(); b.add(&cl(k), "cd", "ee", "00", "-", None, 0).unwrap(); }
    let walk = |b: &Ballots| {
        let (mut seen, mut after, mut pages) = (vec![], None::<String>, 0);
        loop {
            let mut m = Msg::new("RESULTS zkp://net/ab").with("until", "2");
            if let Some(a) = &after { m = m.with("after", a); }
            let r = b.page(&m, 3, 0).unwrap();
            assert!(r.encode().len() < MAX_MSG as usize);
            pages += 1;
            for (_, v) in r.f.iter().filter(|x| x.0.starts_with('r')) {
                assert!(v.ends_with(";ee;ff;-"));
                let k = (0..200).map(cl).find(|c| c.until == 2 && v.starts_with(&format!("{};", frs(&c.nul)))).unwrap();
                after = Some(hex(&<sha2::Sha256 as sha2::Digest>::digest(k.stmt())));
                seen.push(v.clone());
            }
            if r.get("more").is_err() { return (seen, pages); }
        }
    };
    let (all, pages) = walk(&b);
    assert!(all.len() == 100 && pages > 1 && all.iter().collect::<std::collections::HashSet<_>>().len() == 100);
    drop(b);
    // a relay that closes while writing: the last line is unfinished. On opening it is dropped and the next line does not stick to it
    let whole = std::fs::read_to_string(&f).unwrap();
    std::fs::write(&f, &whole[..whole.len() - 7]).unwrap();
    let b = Ballots::open(&f, 0, 0).unwrap();
    assert!(!b.has(&cl(199)) && b.has(&cl(198)));
    b.add(&cl(199), "cd", "ee", "ff", "-", None, 0).unwrap();
    let b = Ballots::open(&f, 0, 0).unwrap();
    assert!((0..200).all(|k| b.has(&cl(k))) && walk(&b).0 == all);
    // a log damaged in the middle is not passed over silently
    std::fs::write(&f, whole.replacen("V 2", "V x", 1)).unwrap();
    assert!(Ballots::open(&f, 0, 0).is_err());
    // votes are taken while compaction runs too
    std::fs::write(&f, &whole).unwrap();
    let b = Ballots::open(&f, 0, 0).unwrap();
    let n = b.tip();
    b.prune_with(11, |_| b.add(&cl(201), "cd", "ee", "ff", "-", None, 0).unwrap()).unwrap();
    let c = Ballots::open(&f, 11, 0).unwrap();
    for b in [&b, &c] { assert!(b.has(&cl(201)) && !b.has(&cl(0)) && b.has(&cl(1)) && b.tip() == n + 1); }
    // expired ones are deleted
    std::fs::write(&f, &whole).unwrap();
    let b = Ballots::open(&f, 11, 0).unwrap();
    assert!(!b.has(&cl(0)) && b.has(&cl(1)));
    assert!(std::fs::metadata(&f).unwrap().len() < whole.len() as u64 * 6 / 10);
}

/// Two jobs opened with the same setup share a program and week; the relay gives both together, the counter separates them.
#[test]
fn two_jobs_from_one_setup_are_counted_apart() {
    let d = dir("joint");
    let net = net(&d.0, 4, 1, &ALL);
    let (k, l) = (d.0.join("k"), lang::Lang::parse(SMALL).unwrap());
    std::fs::create_dir(&k).unwrap();
    let mut s = Setup::new(&l).unwrap();
    s.add("alice").unwrap();
    s.next().unwrap();
    s.add("alice").unwrap();
    s.save(&k).unwrap();
    let jobs = ["a", "b"].map(|n| Job::open(&net, &d.0.join(n), SMALL, n, 1, &HashMap::from([("b".into(), 49.into())]), None, Some(&k), None, None).unwrap());
    assert!(jobs[0].vk == jobs[1].vk && jobs[0].id != jobs[1].id);
    let pk = std::fs::read(d.0.join("a/key.pk")).unwrap();
    for (j, people) in jobs.iter().zip([1..3u64, 1..4]) { for sk in people { j.join(&net, &Card { sk: sk.into(), facts: vec![("a".into(), 7)], list: None, typed: HashMap::new(), allow: Some(j.id.clone()), hits: None, turns: None }, &pk, true).unwrap(); } }
    let n = later(&net, &d.0, &ALL, 2, &|_| ());
    for (j, k) in jobs.iter().zip([2, 3]) { let c = count(&n, j).unwrap(); assert_eq!((c.half, j.tally(&n, &c.docs).unwrap()["y=8"]), (0, k)); }
}

fn public(k: usize) -> String { hex(key(k).verifying_key().as_bytes()) }
fn ready(l: &str, k: &Path) -> Vec<u8> {
    std::fs::create_dir(k).unwrap();
    let mut s = Setup::new(&lang::Lang::parse(l).unwrap()).unwrap();
    s.add("alice").unwrap();
    s.next().unwrap();
    s.add("alice").unwrap();
    s.save(k).unwrap();
    std::fs::read(k.join("key.pk")).unwrap()
}

/// Those who can open jobs are in the network file. An outsider cannot make a relay write a single line even with the same program and key.
#[test]
fn outsiders_cannot_fill_the_ballot_box() {
    let d = dir("consent");
    let net = guarded(&d.0, 4, 1, &ALL, &[public(20), public(21)]);
    let k = d.0.join("k");
    let pk = ready(SMALL, &k);
    let open = |net: &Network, n: &str, by: Option<usize>, b: u64| Job::open(net, &d.0.join(n), SMALL, n, 2, &HashMap::from([("b".to_string(), b.into())]), None, Some(&k), by.map(key).as_ref(), Some(5));
    assert!(open(&net, "none", None, 49).err().unwrap().contains("--opener") && open(&net, "none", Some(22), 49).is_err());
    let (mut a, b) = (open(&net, "a", Some(20), 49).unwrap(), open(&net, "b", Some(21), 49).unwrap());
    assert!(a.vk == b.vk);
    let vote = |j: &Job, sk: u64, x: u64| j.join(&net, &Card { sk: sk.into(), facts: vec![("a".into(), x)], list: None, typed: HashMap::new(), allow: Some(j.id.clone()), hits: None, turns: None }, &pk, true);
    let doc = vote(&a, 1, 7).unwrap();
    // without a permit, with another job's permit, someone else's signature, another network's permit, or a permit with a changed limit
    let p = a.permit.clone().unwrap();
    let c = zkproto::run::check(&net.p, &doc).unwrap();
    let head = &c.data[..p.head];
    let edit = |f: &dyn Fn(&mut Permit)| { let mut x = p.clone(); f(&mut x); Some(x) };
    let sign = |net: &str, k: usize, head: &[ark_bn254::Fr]| Some(Permit::sign(net, &key(k), &c.program, 2, head, 5, 0));
    for (i, bad) in [None, b.permit.clone(), sign(&net.id, 22, head), sign("00", 20, head), edit(&|x| x.max = 6), edit(&|x| x.head -= 1), sign(&net.id, 20, &[]), edit(&|x| x.opener = key(21).verifying_key())].into_iter().enumerate() {
        a.permit = bad;
        assert!(vote(&a, 2, 7).unwrap_err().contains("NO_PERMIT"), "{i}");
    }
    // an attacker sets up its own job with the same key; its proofs are valid but it has no permit
    let free = Network { openers: vec![], ..net.clone() };
    let mut own = open(&free, "cheat", None, 64).unwrap();
    for permit in [None, Some(p.clone())] { own.permit = permit; assert!(vote(&own, 7, 8).unwrap_err().contains("NO_PERMIT")); }
    assert!(Job::load(&net, &d.0.join("cheat")).is_err());
    // deleting or changing the permit in job.txt
    let f = d.0.join("a/job.txt");
    let t = std::fs::read_to_string(&f).unwrap();
    for bad in [t.replace("permit: 5;", "permit: 9;"), t.replace(&format!("permit: {}", p.text()), "permit: -"), t.replace(&format!("permit: {}\n", p.text()), "")] { assert!(bad != t); std::fs::write(&f, bad).unwrap(); assert!(Job::load(&net, &d.0.join("a")).is_err()); }
    std::fs::write(&f, &t).unwrap();
    assert!(Job::load(&net, &d.0.join("a")).unwrap().permit == Some(p));
}

/// In a job with a member list the limit is the number of members: all fit. Completing missing signatures is done with the permit too.
#[test]
fn every_member_has_a_reserved_place() {
    let d = dir("yer");
    let net = guarded(&d.0, 4, 1, &ALL, &[public(20)]);
    let a = Job::open(&net, &d.0.join("a"), POLL, "a", 2, &HashMap::from([("last".into(), 3.into())]), Some(members(1, 5)), None, Some(&key(20)), None).unwrap();
    assert!(a.describe().contains("at most 5 answers") && Job::load(&net, &d.0.join("a")).unwrap().permit == a.permit);
    let pk = std::fs::read(d.0.join("a/key.pk")).unwrap();
    for sk in 1..6 { a.join(&net, &person(sk, 2, &a), &pk, true).unwrap(); }
    // two relays lose their box: completed to the two remaining signatures (f+1)
    let n = later(&net, &d.0, &ALL, 3, &|p| for i in 1..3 { std::fs::remove_file(p.join(format!("log{i}.votes"))).unwrap() });
    let r = count(&n, &a).unwrap();
    assert_eq!((r.docs.len(), r.half), (5, 0));
}

/// In a program without a list whoever opens the job states the limit. The limit stops only that job and is not forgotten when a relay reopens.
#[test]
fn a_full_job_does_not_stop_others() {
    let d = dir("limit");
    let net = guarded(&d.0, 4, 1, &ALL, &[public(20)]);
    let k = d.0.join("k");
    let pk = ready(SMALL, &k);
    let b = HashMap::from([("b".to_string(), 49.into())]);
    let open = |n: &str, votes| Job::open(&net, &d.0.join(n), SMALL, n, 2, &b, None, Some(&k), Some(&key(20)), votes);
    assert!(open("x", None).err().unwrap().contains("--votes") && open("x", Some(0)).is_err());
    // if the mark depends on a value someone else can choose, the list does not count as a limit
    let loose = POLL.replace("mark me", "mark me + choice");
    assert!(Job::open(&net, &d.0.join("g"), &loose, "g", 2, &HashMap::from([("last".into(), 3.into())]), Some(members(1, 5)), None, Some(&key(20)), None).err().unwrap().contains("--votes"));
    let (two, more) = (open("two", Some(2)).unwrap(), open("many", Some(100)).unwrap());
    let vote = |n: &Network, j: &Job, sk: u64| j.join(n, &Card { sk: sk.into(), facts: vec![("a".into(), 7)], list: None, typed: HashMap::new(), allow: Some(j.id.clone()), hits: None, turns: None }, &pk, true);
    vote(&net, &two, 1).unwrap();
    vote(&net, &two, 2).unwrap();
    let full = |n: &Network| { let e = vote(n, &two, 3).unwrap_err(); assert!(e.contains("answer limit") && !e.contains("--direct"), "{e}"); };
    full(&net);
    vote(&net, &two, 1).unwrap(); // the certificate of an old vote can still be obtained
    for sk in 1..5 { vote(&net, &more, sk).unwrap(); }
    let n = later(&net, &d.0, &ALL, 1, &|_| ());
    full(&n);
    vote(&n, &more, 9).unwrap();
}

/// If one opener fills its share the others' shares remain; marks count against the share too.
#[test]
fn an_opener_can_only_fill_its_own_share() {
    let d = dir("pay");
    let f = d.0.join("v");
    let mut b = Ballots::open(&f, 0, 2).unwrap();
    assert_eq!(b.share, 128 << 20);
    b.share = 40_000;
    let cl = |k: u64| zkproto::run::Claimed { program: "ab".into(), until: 2, nul: (0..8).map(|i| (100 * k + i).into()).collect(), data: vec![1.into()], once: vec![] };
    let by = |k: usize| Permit::sign("n", &key(k), "ab", 2, &[1.into()], 1_000_000, 0);
    let mut n = 0;
    while n < 100 && b.room(&cl(n), Some(&by(20))).is_ok() { b.add(&cl(n), "cd", "ee", "ff", "-", Some(&by(20)), 0).unwrap(); n += 1; }
    assert_eq!(n, 20); // 8 marks * 256 bytes
    b.room(&cl(n), Some(&by(21))).unwrap();
    // after reopening too
    let mut b = Ballots::open(&f, 0, 2).unwrap();
    b.share = 40_000;
    assert_eq!((b.room(&cl(n), Some(&by(20))), b.room(&cl(n), Some(&by(21)))), (Err("507 RUNS_FULL".into()), Ok(())));
    // a deleted job gives its share back
    b.prune(11).unwrap();
    b.room(&cl(n), Some(&by(20))).unwrap();
    assert!(Network::text(1, 0, &(0..4).map(|i| format!("{}@h:{i}", public(i))).collect::<Vec<_>>(), &[public(20), public(20)]).is_err());
}

/// The verification key takes space too: making up a new program for each result does not get past the limit. A box with room asks for no work.
#[test]
fn keys_count_and_a_fuller_box_asks_for_more_work() {
    let d = dir("work");
    let f = d.0.join("v");
    let vk = "ab".repeat(4000);
    let cl = |g: u64, k: u64| zkproto::run::Claimed { program: format!("a{g}"), until: 2, nul: vec![k.into()], data: vec![1.into()], once: vec![] };
    let mut b = Ballots::open(&f, 0, 0).unwrap();
    b.share = 100_000;
    let mut seen = vec![b.toll()];
    for g in 0..13 { b.room(&cl(g, 0), None).unwrap(); b.add(&cl(g, 0), &vk, "ee", "ff", "-", None, 0).unwrap(); seen.push(b.toll()); }
    assert_eq!(b.room(&cl(13, 0), None), Err("507 RUNS_FULL".into()));
    assert_eq!(seen, [0, 0, 0, 0, 0, 0, 0, 18, 19, 20, 21, 22, 22, 22]);
    let mut b = Ballots::open(&f, 0, 0).unwrap();
    b.share = 100_000;
    assert_eq!((b.toll(), b.room(&cl(13, 0), None)), (22, Err("507 RUNS_FULL".into())));
    b.prune(11).unwrap();
    assert_eq!(b.toll(), 0);
    // the key of one program is charged once per person; a second opener does not benefit from what another paid
    let by = |k: usize| Permit::sign("n", &key(k), "a0", 2, &[1.into()], 1_000_000, 0);
    let mut b = Ballots::open(&d.0.join("w"), 0, 2).unwrap();
    b.share = 9000;
    for k in 0..3 { b.add(&cl(0, k), &vk, "ee", "ff", "-", Some(&by(20)), 0).unwrap(); }
    b.room(&cl(0, 9), Some(&by(20))).unwrap();
    b.share = 8100;
    b.add(&cl(0, 5), &vk, "ee", "ff", "-", Some(&by(21)), 0).unwrap();
    assert!(b.room(&cl(0, 9), Some(&by(21))).is_err());
}

/// In a network without an opener list a relay that fills up asks for work; the client adds it by itself, and it is not asked when repeating an approved result.
#[test]
fn a_filling_relay_asks_for_work_and_voters_still_get_through() {
    use zkproto::{client::ask, gate::effort};
    let d = dir("full");
    let a = net(&d.0, 4, 1, &ALL);
    let (j, pk) = open(&a, &d.0, "x");
    for sk in 1..=3 { j.join(&a, &person(sk, 1, &j), &pk, true).unwrap(); }
    let t = std::fs::read_to_string(d.0.join("log0.votes")).unwrap();
    let all: Vec<_> = t.lines().filter(|l| l.starts_with("V ")).map(|l| {
        let v: Vec<_> = l.split(' ').collect();
        let i: Vec<_> = v[4].split(';').collect();
        Msg::new(&format!("RUN zkp://net/{}", v[2])).with("until", v[1]).with("nul", i[0]).with("data", i[1]).with("proof", i[2]).with("vk", hex(&j.vk))
    }).collect();
    assert_eq!(all.len(), 3);
    let one = t.lines().find(|l| l.starts_with("V ")).unwrap().len() + 1 + 2 * j.vk.len();
    // a separate relay: the first result fills seven tenths of the box
    let e = dir("full2");
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let mut b = net(&e.0, 4, 1, &[1, 2, 3]); // the others only answer what 0 asks at startup
    b.at[0] = l.local_addr().unwrap().to_string();
    let (n, log, lim) = (b.clone(), e.0.join("log0"), zkproto::door::Limits { room: one * 100 / 75, ..Default::default() });
    std::thread::spawn(move || relay_with(n, key(0), &log, l, lim).unwrap());
    let say = |m: &Msg| b.call(0, m).unwrap().head;
    assert_eq!(say(&all[0]), "200 ACK");
    assert_eq!(say(&all[1]), "503 BUSY 20");
    assert_eq!(say(&all[0]), "200 ACK"); // already in the box
    let low = std::iter::repeat_with(|| zkproto::gate::stamp(all[1].clone(), 18)).find(|m| effort(m) < 20).unwrap();
    assert_eq!(say(&low), "503 BUSY 20");
    assert_eq!(say(&all[2].clone().with("work", low.get("work").unwrap())), "503 BUSY 20"); // work cannot be moved to another result
    assert_eq!(ask(&b, 0, &all[1]).unwrap().head, "200 ACK");
}

/// A flood of idle connections: an attacker holds all places, reconnects when dropped, sends some byte by byte, and occupies some carrying places.
#[test]
fn idle_connections_cannot_lock_voters_out() {
    use std::{io::{Read, Write}, net::TcpStream, sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst}, time::Duration};
    let d = dir("flood");
    let ls: Vec<_> = (0..4).map(|_| TcpListener::bind("127.0.0.1:0").unwrap()).collect();
    let base = net(&d.0, 4, 1, &[]);
    let net = Network { at: ls.iter().map(|l| l.local_addr().unwrap().to_string()).collect(), ..base };
    // 30 attackers cycle ~30 connections/s through 24 places: an idle connection lives ~0.8 s. At the real door with 256 places this equals ~300 connections/s
    let lim = zkproto::door::Limits { busy: 24, carry: 8, life: Duration::from_secs(60), ..Default::default() };
    for (i, l) in ls.into_iter().enumerate() { let (n, log) = (net.clone(), d.0.join(format!("log{i}"))); std::thread::spawn(move || relay_with(n, key(i), &log, l, lim).unwrap()); }
    let (j, pk) = open(&net, &d.0, "x");
    let (stop, held) = (AtomicBool::new(false), AtomicUsize::new(0));
    std::thread::scope(|s| {
        struct Stop<'a>(&'a AtomicBool);
        impl Drop for Stop<'_> { fn drop(&mut self) { self.0.store(true, SeqCst); } }
        let _stop = Stop(&stop);
        for i in 0..4 { for k in 0..30 {
            let (net, stop, held) = (&net, &stop, &held);
            s.spawn(move || while !stop.load(SeqCst) {
                let Ok(mut c) = TcpStream::connect(&net.at[i]) else { std::thread::sleep(Duration::from_millis(50)); continue };
                c.set_read_timeout(Some(Duration::from_millis(50))).unwrap();
                held.fetch_add(1, SeqCst);
                let mut l = None;
                if k % 3 == 1 { let _ = c.write_all(&[0, 0, 64, 0]); } // promises 16 KB and sends byte by byte
                if k % 3 == 0 { if let Ok(mut x) = Link::dial(Box::new(c.try_clone().unwrap()), &net.id, &net.p.keys[i]) { let _ = x.say(&Msg::new(&format!("VIA {}", (i + 1) % 4))); l = Some(x); } }
                // hold until closed
                while !stop.load(SeqCst) { if k % 3 == 1 && c.write_all(&[0]).is_err() { break; } match c.read(&mut [0; 512]) { Ok(0) => break, Err(e) if !matches!(e.kind(), std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut) => break, _ => {} } }
                drop(l);
                std::thread::sleep(Duration::from_millis(200));
            });
        } }
        std::thread::sleep(Duration::from_millis(500));
        assert!(held.load(SeqCst) >= 120);
        for sk in 1..6 { j.join(&net, &person(sk, 2, &j), &pk, sk % 2 == 0).unwrap_or_else(|e| panic!("{sk}: {e}")); }
    });
}

/// Even with room to spare, one that sends byte by byte is dropped at the end of `life`.
#[test]
fn a_dripping_connection_ends_on_time() {
    use std::{io::Write, time::{Duration, Instant}};
    let d = dir("drip");
    let net = net(&d.0, 4, 1, &[]);
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let at = l.local_addr().unwrap();
    let log = d.0.join("log0");
    std::thread::spawn(move || relay_with(net, key(0), &log, l, zkproto::door::Limits { life: Duration::from_secs(2), ..Default::default() }).unwrap());
    let (mut c, t) = (std::net::TcpStream::connect(at).unwrap(), Instant::now());
    c.write_all(&[0, 0, 64, 0]).unwrap();
    while c.write_all(&[0]).is_ok() && t.elapsed() < Duration::from_secs(8) { std::thread::sleep(Duration::from_millis(100)); }
    assert!((2..5).contains(&t.elapsed().as_secs()), "{:?}", t.elapsed());
}

/// Dropping a connection or two changes neither the request nor the choice of entry: an attacker cannot change a person's entry with a flood.
#[test]
fn dropped_connections_do_not_change_the_entry() {
    let d = dir("entry");
    let net = net(&d.0, 4, 1, &ALL);
    let rough = |drop: usize| Network { at: net.at.iter().map(|to| {
        let (l, to) = (TcpListener::bind("127.0.0.1:0").unwrap(), to.clone());
        let at = l.local_addr().unwrap().to_string();
        std::thread::spawn(move || for (k, a) in l.incoming().flatten().enumerate() {
            if k < drop { continue; }
            let b = std::net::TcpStream::connect(&to).unwrap();
            for (mut x, mut y) in [(a.try_clone().unwrap(), b.try_clone().unwrap()), (b, a)] { std::thread::spawn(move || { let _ = std::io::copy(&mut x, &mut y); let _ = y.shutdown(std::net::Shutdown::Both); }); }
        });
        at
    }).collect(), ..net.clone() };
    for sk in 1..6u64 {
        let way = rough(2);
        let h = Hidden::new(&way, sk.into()).unwrap();
        assert_eq!(h.entry, Hidden::new(&net, sk.into()).unwrap().entry);
        assert!((0..4).all(|i| h.call(i, &Msg::new("TICK zkp://net/x")).is_some() == (i != h.entry)));
    }
    assert_eq!(rough(2).call(0, &Msg::new("TICK zkp://net/x")).unwrap().head, "405 ONLY_RUN");
}

/// Filling the carrying places with empty tunnels while there is room for connections does not shut down the entry.
#[test]
fn idle_tunnels_cannot_close_an_entry() {
    let d = dir("tunnel");
    let ls: Vec<_> = (0..4).map(|_| TcpListener::bind("127.0.0.1:0").unwrap()).collect();
    let net = Network { at: ls.iter().map(|l| l.local_addr().unwrap().to_string()).collect(), ..net(&d.0, 4, 1, &[]) };
    for (i, l) in ls.into_iter().enumerate() { let (n, log) = (net.clone(), d.0.join(format!("log{i}"))); std::thread::spawn(move || relay_with(n, key(i), &log, l, zkproto::door::Limits { carry: 4, ..Default::default() }).unwrap()); }
    let hold: Vec<_> = (0..4).flat_map(|i| (0..10).map(move |_| i)).map(|i| {
        let mut l = Link::dial(Box::new(std::net::TcpStream::connect(&net.at[i]).unwrap()), &net.id, &net.p.keys[i]).unwrap();
        l.say(&Msg::new(&format!("VIA {}", (i + 1) % 4))).unwrap();
        assert_eq!(l.hear().unwrap().head, "200 OK");
        l
    }).collect();
    let h = Hidden::new(&net, 1.into()).unwrap();
    for i in 0..4 { assert_eq!(h.call(i, &Msg::new("TICK zkp://net/x")).is_some(), i != h.entry); }
    drop(hold);
}

/// Results of live and non-live jobs opened with the same key are requested from the same page; only past days of the live one are given early.
#[test]
fn pages_of_an_open_week_show_only_live_results_of_past_days() {
    let d = std::env::temp_dir().join(format!("zkp-day-{}", std::process::id()));
    let tag = zkproto::ballot::live_tag();
    let cl = |k: u64, live: bool| zkproto::run::Claimed { program: "ab".into(), until: 2, nul: vec![k.into()], data: [vec![7.into(), if live { tag } else { 0.into() }], vec![k.into(); 20]].concat(), once: vec![] };
    let mut b = zkproto::ballot::Ballots::open(&d, 0, 1).unwrap();
    // 0-99 live, yesterday; 100-149 live, today; 150-199 not live, yesterday
    for k in 0..200 { b.add(&cl(k, k < 150), "cd", "ee", "ff", "-", None, if (100..150).contains(&k) { 4 } else { 3 }).unwrap(); }
    for _ in 0..3 {
        let seen = |week: u64, day: u64| {
            let (mut v, mut after) = (vec![], None::<String>);
            loop {
                let m = Msg::new("RESULTS zkp://net/ab").with("until", "2");
                let r = b.page(&match &after { Some(a) => m.with("after", a), None => m }, week, day)?;
                let items: Vec<_> = r.f.iter().filter(|x| x.0.starts_with('r')).map(|x| zkproto::ballot::Vote::parse("ab", 2, x.1).unwrap().c).collect();
                assert!(!items.is_empty());
                after = Some(hex(&<sha2::Sha256 as sha2::Digest>::digest(items.last().unwrap().stmt())));
                v.extend(items);
                if r.get("more").is_err() { return Ok::<_, String>(v); }
            }
        };
        assert_eq!(seen(0, 3).unwrap_err(), "425 OPEN");
        let v = seen(0, 4).unwrap();
        assert!(v.len() == 100 && (0..100).all(|k| v.contains(&cl(k, true))));
        assert_eq!((seen(2, 5).unwrap().len(), seen(3, 5).unwrap().len(), seen(99, 700).unwrap_err()), (150, 200, "410 GONE".to_string()));
        drop(b);
        b = zkproto::ballot::Ballots::open(&d, 0, 1).unwrap(); // the days are the same from disk and from a rewritten file
    }
    std::fs::remove_file(&d).unwrap();
}

/// A job has no ban list; with `unbanned` the job does not open, rather than the line silently doing nothing.
#[test]
fn a_job_cannot_ask_for_a_ban_list() {
    let d = dir("ban");
    let net = net(&d.0, 4, 1, &[]);
    let e = Job::open(&net, &d.0.join("a"), "secret born\nlist u\nmember card(id(me), born)\nunbanned\nmark me", "a", 2, &HashMap::new(), Some(members(1, 5)), None, None, None).err().unwrap();
    assert!(e.contains("used only on pages"), "{e}");
}
