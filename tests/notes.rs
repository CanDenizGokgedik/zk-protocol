//! Private notes: a private result of one job is used once in the next job without showing its owner.
use ark_bn254::Fr;
use ark_ff::One;
use ark_relations::r1cs::ConstraintSystem;
use ed25519_dalek::SigningKey;
use std::{collections::HashMap, net::TcpListener, path::{Path, PathBuf}};
use zkproto::{lang::{address, address_parse, address_text, Circuit, Lang, Note, Sent}, node::*, run, web::Card, wire::*, zk};

fn holds(c: &Circuit, p: &[Fr]) -> bool { let cs = ConstraintSystem::new_ref(); c.constrain(cs.clone(), p).is_ok() && cs.is_satisfied().unwrap() }
fn circuit(src: &str, me: u64, inputs: &[(&str, u64)], notes: &[Note]) -> Circuit {
    let mut c = Circuit::empty(Lang::parse(src).unwrap());
    c.x.secret.insert("me".into(), me.into());
    for (k, v) in inputs { c.x.secret.insert(k.to_string(), (*v).into()); }
    c.x.scope = 77.into();
    c.x.notes = notes.to_vec();
    c
}
const GIVE: &str = "input a\ninput b\noutput t = a + b\ngive a, a * b\nmark me";
const TAKE: &str = "take x, y\noutput z = y";

#[test]
fn a_note_carries_the_values_and_only_its_owner_opens_it() {
    let a = circuit(GIVE, 5, &[("a", 3), ("b", 4)], &[]).solve(&[]).unwrap();
    let p = a.public();
    assert!(holds(&a, &p));
    for i in (0..p.len()).filter(|i| ![0, 3].contains(i)) { let mut q = p.clone(); q[i] += Fr::one(); assert!(!holds(&a, &q), "{i}"); }
    { let mut q = p.clone(); q[0] += Fr::one(); assert!(!holds(&a, &q)); } // the note's last week comes from the end of the job
    let n = a.given().unwrap();
    assert_eq!((n.len(), &n[0].vals, p[p.len() - 1]), (1, &vec![Fr::from(3), Fr::from(12)], n[0].leaf(5.into())));
    assert_eq!(Note::parse(&n[0].text()).unwrap(), n[0]);
    // a recomputed note is the same; a note of another person, input or job has another blinding
    let blind = |me: u64, b: u64, scope: u64| { let mut c = circuit(GIVE, me, &[("a", 3), ("b", b)], &[]); c.x.scope = scope.into(); c.solve(&[]).unwrap().given().unwrap()[0].blind };
    assert_eq!(blind(5, 4, 77), n[0].blind);
    for x in [blind(6, 4, 77), blind(5, 5, 77), blind(5, 4, 78)] { assert_ne!(x, n[0].blind); }
    let leaves = vec![Fr::from(9), n[0].leaf(5.into()), Fr::from(8)];
    let b = circuit(TAKE, 5, &[], &n).solve(&leaves).unwrap();
    let q = b.public();
    assert!(holds(&b, &q) && q[q.len() - 1] == Fr::from(12) && !q.contains(&leaves[1]) && !q.contains(&3.into()));
    for i in (0..q.len()).filter(|i| ![0, 6].contains(i)) { let mut r = q.clone(); r[i] += Fr::one(); assert!(!holds(&b, &r), "{i}"); }
    // someone else, another value, another blinding, a note not in the list
    assert!(circuit(TAKE, 6, &[], &n).solve(&leaves).is_err() && circuit(TAKE, 5, &[], &n).solve(&[1.into()]).is_err());
    for f in [&|n: &mut Note| n.vals[1] += Fr::one(), &|n: &mut Note| n.blind += Fr::one()] as [&dyn Fn(&mut Note); 2] { let mut m = n.clone(); f(&mut m[0]); assert!(circuit(TAKE, 5, &[], &m).solve(&leaves).is_err()); let mut c = b.clone(); c.x.notes = m; assert!(!holds(&c, &q)); }
    let mut c = b.clone();
    c.x.secret.insert("me".into(), 6.into());
    assert!(!holds(&c, &q));
}

#[test]
fn one_note_cannot_fill_two_places() {
    let n = circuit(GIVE, 5, &[("a", 3), ("b", 4)], &[]).solve(&[]).unwrap().given().unwrap()[0].clone();
    let m = Note { blind: 1.into(), exp: 52, vals: vec![3.into(), 12.into()] };
    let leaves = [n.leaf(5.into()), m.leaf(5.into())];
    let src = "take a, b\ntake c, d\noutput t = a + c";
    let two = circuit(src, 5, &[], &[n.clone(), m.clone()]).solve(&leaves).unwrap();
    assert!(holds(&two, &two.public()) && two.x.marks[0] != two.x.marks[1]);
    assert!(circuit(src, 5, &[], &[n.clone(), n.clone()]).solve(&leaves).err().unwrap().contains("twice"));
    // someone who modifies the client and tries anyway: both marks come out equal, and the relay refuses a repeated mark
    let mut c = two.clone();
    c.x.notes[1] = n.clone();
    c.x.paths[1] = c.x.paths[0].clone();
    c.x.marks[1] = c.x.marks[0];
    (c.x.once[3], c.x.once[4]) = (c.x.once[1], c.x.once[2]);
    let p = c.public();
    assert!(holds(&c, &p));
    let msg = Msg::new("").with("until", "1").with("nul", frs(&c.x.marks)).with("data", frs(&p[8..]));
    assert_eq!(run::Claimed::parse(&msg, "x".into()).unwrap_err(), "400 REPEATED_NUL");
    let once = |v: &[Fr]| run::Claimed::parse(&msg.clone().with("nul", "").with("once", frs(v)), "x".into()).map(|_| ());
    once(&two.x.once).unwrap();
    // repeated, missing, off-curve, small-order and identity points
    let o = &two.x.once;
    for bad in [c.x.once.clone(), vec![], o[..1].to_vec(), o[..4].to_vec(), vec![o[0], o[1], o[1]], vec![o[0], 0.into(), -Fr::one()], vec![o[0], 0.into(), 1.into()], vec![-Fr::one(), o[1], o[2]]] { assert_eq!(once(&bad).unwrap_err(), "400 BAD once"); }
    // marks of one note in two separate jobs cannot be linked, in one job they are the same
    let mark = |scope: u64| { let mut c = circuit(TAKE, 5, &[], std::slice::from_ref(&n)); c.x.scope = scope.into(); c.solve(&leaves).unwrap().x.marks[0] };
    assert!(mark(1) == mark(1) && mark(1) * Fr::from(2) != mark(2));
}

#[test]
fn the_language_guards_notes() {
    for bad in ["give me", "let x = me * 2\ngive x", "give id(me)", "input x\ngive x == 1", "give 1, 2, 3, 4, 5", "take a, b, c, d, e", "take a, a", "take me", "list u\ntake a", "take a\nlist u\nmember card(id(me), a)", "give", "take", "take 3", "take a\ntake b\ntake c\ntake d\ntake e", "take a\ntally a 3", "send", "send me", "send id(me)", "input send", "give 1\ngive 2\nsend 3\nsend 4\nsend 5"] { assert!(Lang::parse(bad).is_err(), "{bad}"); }
    let l = Lang::parse("take a\ngive a - 1\noutput a").unwrap();
    assert_eq!((l.marks, l.gives.len(), l.takes.len(), l.list), (1, 1, 1, true));
}

fn key(i: usize) -> SigningKey { SigningKey::from_bytes(&[i as u8 + 1; 32]) }
struct Dir(PathBuf);
impl Drop for Dir { fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); } }
const ALL: [usize; 4] = [0, 1, 2, 3];
/// The same network `weeks` weeks later; the relays start with copies of the logs in `old`.
fn network(d: &Path, old: Option<(&Network, &Path)>, weeks: u64) -> (Network, PathBuf) { on_day(d, old, 7 * weeks) }
fn on_day(d: &Path, old: Option<(&Network, &Path)>, days: u64) -> (Network, PathBuf) {
    let to = d.join(format!("g{days}"));
    std::fs::create_dir(&to).unwrap();
    let ls: Vec<_> = ALL.iter().map(|_| TcpListener::bind("127.0.0.1:0").unwrap()).collect();
    let at: Vec<_> = ls.iter().map(|l| l.local_addr().unwrap().to_string()).collect();
    let n = match old {
        Some((n, from)) => { for f in std::fs::read_dir(from).unwrap() { let f = f.unwrap().path(); if f.file_name().unwrap().to_str().unwrap().starts_with("log") { std::fs::copy(&f, to.join(f.file_name().unwrap())).unwrap(); } } Network { at, start: zkproto::web::today() - days, ..n.clone() } }
        None => Network { start: zkproto::web::today(), ..Network::parse(&Network::text(1, 0, &at.iter().enumerate().map(|(i, a)| format!("{}@{a}", hex(key(i).verifying_key().as_bytes()))).collect::<Vec<_>>(), &[]).unwrap()).unwrap() },
    };
    for (i, l) in ls.into_iter().enumerate() { let (n, log) = (n.clone(), to.join(format!("log{i}"))); std::thread::spawn(move || relay(n, key(i), &log, l).unwrap()); }
    (n, to)
}
fn go(n: &Network, d: &Path, j: &Job, sk: u64, typed: &[(&str, u64)], held: &[Note]) -> Result<(Msg, Vec<Note>), String> { pay(n, d, j, sk, typed, held, &[]).map(|r| (r.0, r.1)) }
fn pay(n: &Network, d: &Path, j: &Job, sk: u64, typed: &[(&str, u64)], held: &[Note], to: &[Fr]) -> Result<(Msg, Vec<Note>, Vec<Sent>), String> {
    let c = Card { sk: sk.into(), facts: vec![], list: None, typed: typed.iter().map(|(k, v)| (k.to_string(), *v)).collect(), allow: Some(j.id.clone()), hits: None, turns: None };
    let (mut got, mut out) = (vec![], vec![]);
    let m = j.join_with(n, &c, &std::fs::read(d.join(&j.name).join("key.pk")).unwrap(), true, held, to, &mut |x, s| { (got, out) = (x.to_vec(), s.to_vec()); Ok(()) })?;
    Ok((m, got, out))
}

#[test]
fn a_private_result_moves_through_three_jobs() {
    let d = Dir(std::env::temp_dir().join(format!("zkp-notes-{}", std::process::id())));
    let _ = std::fs::remove_dir_all(&d.0);
    std::fs::create_dir(&d.0).unwrap();
    let d = &d.0;
    let (n, at) = network(d, None, 0);
    let open = |n: &Network, name: &str, src: &str, from: Option<&str>| { Job::open_from(n, &d.join(name), src, name, 1, &HashMap::new(), None, None, None, None, from.map(|f| d.join(f)).as_deref(), false)?; Job::load(n, &d.join(name)) };
    let a = open(&n, "exam", "input points\nassert points <= 100\ngive points\nmark me", None).unwrap();
    let other = open(&n, "other", "input points\nassert points <= 100\ngive points\nmark me", None).unwrap();
    let got: Vec<_> = [(1, 80), (2, 30), (3, 60)].iter().map(|(sk, p)| go(&n, d, &a, *sk, &[("points", *p)], &[]).unwrap()).collect();
    let stray = go(&n, d, &other, 1, &[("points", 99)], &[]).unwrap();
    // nothing is sent for a note that cannot be stored
    let c = Card { sk: 4.into(), facts: vec![], list: None, typed: HashMap::from([("points".into(), 5)]), allow: Some(a.id.clone()), hits: None, turns: None };
    assert!(a.join(&n, &c, &std::fs::read(d.join("exam/key.pk")).unwrap(), true).unwrap_err().contains("--keep"));
    const NEXT: &str = "input choice\ntake points\nassert points >= 50\ngive points - 50\noutput choice";
    assert!(open(&n, "early", NEXT, Some("exam")).err().unwrap().contains("still open"));
    assert!(open(&n, "none", NEXT, None).err().unwrap().contains("--from"));
    let (n, at) = network(d, Some((&n, &at)), 2);
    let b = open(&n, "prize", NEXT, Some("exam")).unwrap();
    assert!(b.describe().contains("3 notes in the list"));
    // its owner, once; repeating the same answer is safe
    let one = go(&n, d, &b, 1, &[("choice", 7)], &got[0].1).unwrap();
    assert_eq!(go(&n, d, &b, 1, &[("choice", 7)], &got[0].1).unwrap().1, one.1);
    assert!(go(&n, d, &b, 1, &[("choice", 8)], &got[0].1).unwrap_err().contains("was spent"));
    let three = go(&n, d, &b, 3, &[("choice", 9)], &got[2].1).unwrap();
    // a note that fails the condition, a stolen one, one from another job and a nonexistent one
    assert!(go(&n, d, &b, 2, &[("choice", 7)], &got[1].1).unwrap_err().contains("points >= 50"));
    for (sk, x) in [(2, &got[0].1[..]), (1, &stray.1), (4, &[])] { assert!(go(&n, d, &b, sk, &[("choice", 7)], x).unwrap_err().contains("you have no note")); }
    // the certificate shows neither the note nor the points
    for m in [&one.0, &three.0] { let c = run::check(&n.p, m).unwrap(); for (x, sk, p) in [(&got[0], 1u64, 80u64), (&got[2], 3, 60)] { assert!(!c.data.contains(&x.1[0].leaf(sk.into())) && !c.data.contains(&p.into()) && !c.data.contains(&x.1[0].blind)); } }
    assert_eq!(b.check(&n, &one.0).unwrap().1, vec![Fr::from(7)]);
    // no certificate of another job, unsigned or damaged, can be put in the list; removing one changes the job
    let f = d.join("prize/notes.txt");
    let t = std::fs::read_to_string(&f).unwrap();
    let load = |x: &str| { std::fs::write(&f, x).unwrap(); let r = Job::load(&n, &d.join("prize")); std::fs::write(&f, &t).unwrap(); r };
    assert!(load(&format!("{t}{}", stray.0.encode())).err().unwrap().contains("of another job"));
    let mut fake = got[0].0.clone();
    let mut data = fake.frs("data").unwrap();
    *data.last_mut().unwrap() = Note { blind: 1.into(), exp: 53, vals: vec![100.into()] }.leaf(4.into());
    fake.f.insert("data".into(), frs(&data));
    assert!(load(&format!("{t}{}", fake.encode())).is_err() && load("").is_err());
    let less = load(t.split_inclusive("\n\n").skip(1).collect::<String>().as_str()).unwrap();
    assert_ne!(less.id, b.id);
    assert_eq!(load(&t).unwrap().id, b.id);
    // a third job, from the second's notes
    let (n, _) = network(d, Some((&n, &at)), 4);
    let c = open(&n, "last", "take rest\noutput rest", Some("prize")).unwrap();
    let last = go(&n, d, &c, 1, &[], &one.1).unwrap();
    assert_eq!(c.check(&n, &last.0).unwrap().1, vec![Fr::from(30)]);
    assert!(go(&n, d, &c, 1, &[], &got[0].1).unwrap_err().contains("you have no note")); // the first job's note is refused here
}

/// Every tool in a malicious relay's hands: a made-up program showing any public values it likes.
#[derive(Clone)]
struct Junk(Vec<Fr>);
impl ark_relations::r1cs::ConstraintSynthesizer<Fr> for Junk {
    fn generate_constraints(self, cs: ark_relations::r1cs::ConstraintSystemRef<Fr>) -> Result<(), ark_relations::r1cs::SynthesisError> {
        use ark_r1cs_std::{alloc::AllocVar, eq::EqGadget, fields::{fp::FpVar, FieldVar}};
        for v in self.0 { let (p, w) = (FpVar::new_input(cs.clone(), || Ok(v))?, FpVar::new_witness(cs.clone(), || Ok(v))?); p.enforce_equal(&w)?; let _ = w.square()?; }
        Ok(())
    }
}

#[test]
fn a_note_is_spent_once_across_all_jobs() {
    let d = Dir(std::env::temp_dir().join(format!("zkp-one-{}", std::process::id())));
    let _ = std::fs::remove_dir_all(&d.0);
    std::fs::create_dir(&d.0).unwrap();
    let d = &d.0;
    let (n, at) = network(d, None, 0);
    let open = |n: &Network, name: &str, src: &str, weeks: u64, from: Option<&str>| { Job::open_from(n, &d.join(name), src, name, weeks, &HashMap::new(), None, None, None, None, from.map(|f| d.join(f)).as_deref(), false)?; Job::load(n, &d.join(name)) };
    let a = open(&n, "a", "input x\ngive x\nmark me", 1, None).unwrap();
    let got: Vec<_> = (1..=4u64).map(|sk| go(&n, d, &a, sk, &[("x", sk * 10)], &[]).unwrap().1).collect();
    let (n, at) = network(d, Some((&n, &at)), 2);
    let next = "input y\ntake x\noutput y";
    assert!(open(&n, "late", next, 60, Some("a")).err().unwrap().contains("the notes expire"));
    let (b, c) = (open(&n, "b", next, 1, Some("a")).unwrap(), open(&n, "c", next, 12, Some("a")).unwrap());
    go(&n, d, &b, 1, &[("y", 1)], &got[0]).unwrap();
    assert!(go(&n, d, &c, 1, &[("y", 1)], &got[0]).unwrap_err().contains("in another job"));
    // a malicious relay sees 2's note key in the request and wants to have it spent first with a made-up program
    let key2 = got[1][0].key(2.into());
    let p = zkproto::seal::spend_point(key2);
    let junk = |once: Vec<Fr>, until: u64, own: Option<&dyn Fn(&str) -> String>| {
        let pubs = [vec![until.into()], once.clone(), vec![5.into()]].concat();
        let prog = run::Program::new(Junk(pubs.clone()));
        let c = run::Claimed { program: prog.id(), until, nul: vec![], once, data: vec![5.into()] };
        let m = c.put(Msg::new(&format!("RUN zkp://net/{}", c.program))).with("vk", hex(&prog.vk)).with("proof", hex(&zk::prove(&prog.keys, Junk(pubs))));
        let m = match own { Some(f) => m.with("own", f(&c.stmt())), None => m };
        zkproto::client::Net::call(&n, 0, &m).unwrap().head
    };
    let once = |exp: u64| vec![exp.into(), p.x, p.y];
    let sign = |s: &str| hex(&zkproto::seal::own(key2, s));
    assert_eq!(junk(once(53), 3, None), "400 MISSING own");
    assert_eq!(junk(once(53), 3, Some(&|_| sign("another result"))), "403 NOT_OWNER");
    assert_eq!(junk(once(53), 3, Some(&|s| hex(&zkproto::seal::own(7.into(), s)))), "403 NOT_OWNER");
    // a note mark that would be forgotten before the job, or kept forever, is refused
    assert_eq!(junk(once(2), 3, Some(&sign)), "410 NOTE_EXPIRED");
    assert!(junk(once(500), 3, Some(&sign)).starts_with("425 TOO_FAR"));
    go(&n, d, &c, 2, &[("y", 2)], &got[1]).unwrap(); // none of them burned the note
    assert_eq!(junk(once(53), 3, Some(&sign)), "409 NOTE_SPENT");
    // an unfinished spend: whoever counts completes a result that reached two relays, its owner's signature is in the box
    let two = Network { at: n.at.iter().enumerate().map(|(i, a)| if i < 2 { a.clone() } else { format!("127.0.0.1:{}", i + 1) }).collect(), ..n.clone() };
    assert!(go(&two, d, &b, 3, &[("y", 3)], &got[2]).is_err());
    // a note split between two jobs gets a certificate in neither
    let other = Network { at: n.at.iter().enumerate().map(|(i, a)| if i >= 2 { a.clone() } else { format!("127.0.0.1:{}", i + 1) }).collect(), ..n.clone() };
    assert!(go(&two, d, &b, 4, &[("y", 4)], &got[3]).is_err() && go(&other, d, &c, 4, &[("y", 4)], &got[3]).is_err());
    assert!(go(&n, d, &b, 4, &[("y", 4)], &got[3]).is_err() && go(&n, d, &c, 4, &[("y", 4)], &got[3]).is_err());
    let (n, at) = network(d, Some((&n, &at)), 4);
    let r = zkproto::ballot::count(&n, &b).unwrap();
    assert_eq!((r.docs.len(), r.half, b.tally(&n, &r.docs).unwrap().into_iter().collect::<Vec<_>>()), (2, 1, vec![("y=1".to_string(), 1), ("y=3".into(), 1)]));
    // b ages enough to be deleted (3 + 8 < 13), and the note's mark comes back from the compacted log too
    let (n, at) = network(d, Some((&n, &at)), 13);
    let small = |at: &Path| ALL.iter().all(|i| !std::fs::read_to_string(at.join(format!("log{i}"))).unwrap().contains(&run::id(&b.vk)));
    for _ in 0..100 { if small(&at) { break; } std::thread::sleep(std::time::Duration::from_millis(100)); }
    assert!(small(&at));
    assert!(go(&n, d, &c, 1, &[("y", 1)], &got[0]).unwrap_err().contains("in another job"));
    let (n, _) = network(d, Some((&n, &at)), 14);
    assert!(go(&n, d, &c, 1, &[("y", 1)], &got[0]).unwrap_err().contains("in another job"));
    go(&n, d, &c, 2, &[("y", 2)], &got[1]).unwrap(); // its own result is signed again
}

#[test]
fn only_the_receiver_opens_a_sent_note() {
    // mixed line order: public values follow the line order
    let src = "input a\ngive a\nsend a + 1, 7\ngive a + 2\nsend a + 3\nmark me";
    let to = [address(6.into(), 11.into()), address(8.into(), 12.into())];
    let mut c = circuit(src, 5, &[("a", 3)], &[]);
    c.x.to = to.to_vec();
    let c = c.solve(&[]).unwrap();
    let p = c.public();
    let (own, sent) = (c.given().unwrap(), c.sent().unwrap());
    assert!(holds(&c, &p));
    assert_eq!(p[p.len() - 4..], [own[0].leaf(5.into()), sent[0].leaf(), own[1].leaf(5.into()), sent[1].leaf()]);
    assert_eq!((sent[0].to, &sent[0].vals, sent[0].exp, &sent[1].vals), (to[0], &vec![Fr::from(4), Fr::from(7)], 52, &vec![Fr::from(6)]));
    for i in p.len() - 4..p.len() { let mut q = p.clone(); q[i] += Fr::one(); assert!(!holds(&c, &q), "{i}"); }
    // another receiver does not give the same leaf; `give` cannot write to someone else's address (the owner must be `me`)
    let mut d = c.clone();
    d.x.to[0] = to[1];
    assert!(!holds(&d, &p));
    let mut q = p.clone();
    q[p.len() - 4] = Sent { to: to[0], exp: 52, vals: own[0].vals.clone() }.leaf();
    let mut d = c.clone();
    d.x.blinds[0] = to[0];
    assert!(!holds(&d, &q));
    // if the recipient changes, the blinding of one's own notes changes too
    let mut d = circuit(src, 5, &[("a", 3)], &[]);
    d.x.to = vec![to[1], to[0]];
    assert_ne!(d.solve(&[]).unwrap().given().unwrap()[0].blind, own[0].blind);
    // the receiver spends; the sender cannot, with everything it has
    let note = Note { blind: 11.into(), exp: 52, vals: sent[0].vals.clone() };
    assert_eq!(note.leaf(6.into()), sent[0].leaf());
    let t = "take x, y\noutput x";
    assert!(circuit(t, 6, &[], std::slice::from_ref(&note)).solve(&[sent[0].leaf()]).is_ok());
    for (me, blind) in [(5, Fr::from(11)), (5, to[0]), (6, 12.into())] { assert!(circuit(t, me, &[], &[Note { blind, ..note.clone() }]).solve(&[sent[0].leaf()]).is_err()); }
    // two equal notes to one address are a single note and the receiver would lose one: the client does not send them
    let card = Card { sk: 5.into(), facts: vec![], list: None, typed: HashMap::from([("a".into(), 3)]), allow: None, hits: None, turns: None };
    let fill = |to: &[Fr]| card.fill(Lang::parse("input a\nsend a\nsend a").unwrap(), &[], &[], &[], to, 0, 77.into(), 0u64.into(), None).err();
    assert!(fill(&to).is_none() && fill(&[to[0], to[0]]).unwrap().contains("the same address"));
    // address text: every single-letter error is caught
    let a = address_text(to[0]);
    assert_eq!(address_parse(&a), Some(to[0]));
    for i in 0..a.len() { let mut b = a.clone().into_bytes(); b[i] = if b[i] == b'0' { b'1' } else { b'0' }; assert_eq!(address_parse(std::str::from_utf8(&b).unwrap()), None, "{i}"); }
    assert!(address_parse("").is_none() && address_parse("note1").is_none() && address_parse(&a[..a.len() - 1]).is_none() && address_parse(&format!("note1{}é", "0".repeat(63))).is_none());
    assert_eq!(Sent::parse(&sent[0].text()).unwrap(), sent[0]);
}

#[test]
fn a_balance_is_split_and_handed_over() {
    let d = Dir(std::env::temp_dir().join(format!("zkp-carry-{}", std::process::id())));
    let _ = std::fs::remove_dir_all(&d.0);
    std::fs::create_dir(&d.0).unwrap();
    let d = &d.0;
    let (n, at) = network(d, None, 0);
    let open = |n: &Network, name: &str, src: &str, from: Option<&str>| { Job::open_from(n, &d.join(name), src, name, 1, &HashMap::new(), None, None, None, None, from.map(|f| d.join(f)).as_deref(), false)?; Job::load(n, &d.join(name)) };
    let a = open(&n, "first", "give 100\nmark me", None).unwrap();
    let adam = go(&n, d, &a, 1, &[], &[]).unwrap().1;
    let can = go(&n, d, &a, 3, &[], &[]).unwrap().1;
    let (n, at) = network(d, Some((&n, &at)), 2);
    let b = open(&n, "carry", include_str!("../examples/site/transfer.zk"), Some("first")).unwrap();
    assert!(b.describe().contains("sends 1 notes to SOMEONE ELSE") && b.describe().contains("gives you 1 private note"));
    // the receiver (2) gives its address; addresses cannot be missing, extra or repeated
    let to = address(2.into(), 21.into());
    assert!(go(&n, d, &b, 1, &[("amount", 30)], &adam).unwrap_err().contains("--to"));
    assert!(pay(&n, d, &b, 1, &[("amount", 30)], &adam, &[to, to]).unwrap_err().contains("--to"));
    assert!(pay(&n, d, &b, 1, &[("amount", 101)], &adam, &[to]).unwrap_err().contains("amount <= balance"));
    let (doc, rest, sent) = pay(&n, d, &b, 1, &[("amount", 30)], &adam, &[to]).unwrap();
    assert_eq!((rest[0].vals[0], sent.len(), sent[0].vals[0]), (70.into(), 1, 30.into()));
    // the same note cannot be sent to a second person, repeating gives the same note
    assert!(pay(&n, d, &b, 1, &[("amount", 30)], &adam, &[address(4.into(), 1.into())]).unwrap_err().contains("was spent"));
    assert_eq!(pay(&n, d, &b, 1, &[("amount", 30)], &adam, &[to]).unwrap().2, sent);
    // delivery: certificate, value, address, job and identity must match
    let got = b.receive(&n, &doc, &sent[0], 2.into(), 21.into()).unwrap();
    let no = |j: &Job, doc: &Msg, s: &Sent, me: u64, blind: u64| j.receive(&n, doc, s, me.into(), blind.into()).unwrap_err();
    assert!(no(&b, &doc, &Sent { vals: vec![90.into()], ..sent[0].clone() }, 2, 21).contains("does not contain this note"));
    assert!(no(&b, &doc, &Sent { exp: 99, ..sent[0].clone() }, 2, 21).contains("does not contain this note"));
    assert!(no(&b, &doc, &sent[0], 3, 21).contains("to this address") && no(&b, &doc, &sent[0], 2, 22).contains("to this address"));
    assert!(no(&a, &doc, &sent[0], 2, 21).contains("for another job"));
    // unsigned and altered certificates; a note in someone else's certificate
    let fake = Sent { to, exp: sent[0].exp, vals: vec![90.into()] };
    let mut bad = doc.clone();
    let mut data = bad.frs("data").unwrap();
    let k = data.iter().position(|x| *x == sent[0].leaf()).unwrap();
    data[k] = fake.leaf();
    bad.f.insert("data".into(), frs(&data));
    assert!(b.receive(&n, &bad, &fake, 2.into(), 21.into()).is_err());
    let other = pay(&n, d, &b, 3, &[("amount", 5)], &can, &[address(4.into(), 41.into())]).unwrap();
    assert!(no(&b, &other.0, &sent[0], 2, 21).contains("does not contain this note"));
    // a `give` note cannot be passed off as sent, the certificate shows neither amount nor address
    let c = run::check(&n.p, &doc).unwrap();
    for x in [Fr::from(30), 70.into(), 100.into(), to] { assert!(!c.data.contains(&x) && !c.once.contains(&x)); }
    // a third job: receiver and sender spend their own parts, the sender cannot spend the receiver's
    let (n, _) = network(d, Some((&n, &at)), 4);
    let c = open(&n, "last", "take x\noutput x\nmark me", Some("carry")).unwrap();
    let steal = Note { blind: 21.into(), ..got.clone() };
    assert!(go(&n, d, &c, 1, &[], &[steal]).unwrap_err().contains("you have no note"));
    let r = go(&n, d, &c, 2, &[], &[got]).unwrap();
    let q = go(&n, d, &c, 1, &[], &rest).unwrap();
    assert_eq!((c.check(&n, &r.0).unwrap().1, c.check(&n, &q.0).unwrap().1), (vec![Fr::from(30)], vec![Fr::from(70)]));
}

#[test]
fn a_live_job_hands_out_results_a_day_later() {
    use zkproto::client::Net;
    let d = Dir(std::env::temp_dir().join(format!("zkp-live-{}", std::process::id())));
    let _ = std::fs::remove_dir_all(&d.0);
    std::fs::create_dir(&d.0).unwrap();
    let d = &d.0;
    let (n, at) = on_day(d, None, 0);
    let open = |n: &Network, name: &str, src: &str, from: Option<&str>, live: bool| { Job::open_from(n, &d.join(name), src, name, 1, &HashMap::new(), None, None, None, None, from.map(|f| d.join(f)).as_deref(), live)?; Job::load(n, &d.join(name)) };
    let src = "input x\ngive x\noutput y = x\nmark me";
    let (a, slow) = (open(&n, "live", src, None, true).unwrap(), open(&n, "yavas", src, None, false).unwrap());
    assert!(a.describe().contains("the day you answered") && !slow.describe().contains("the day you answered"));
    // the kind is part of the job's identity; changing it in job.txt gives another job
    let f = d.join("live/job.txt");
    let t = std::fs::read_to_string(&f).unwrap();
    assert!(t.contains("live: 1") || t.contains("live 1") || t.contains("live=1"), "{t}");
    let edit = Msg::parse(&t).unwrap().with("live", "0");
    std::fs::write(&f, edit.encode()).unwrap();
    assert_ne!(Job::load(&n, &d.join("live")).unwrap().id, a.id);
    std::fs::write(&f, &t).unwrap();
    assert!(open(&n, "seal", "input x\ntally x 3\nmark me", None, true).err().unwrap().contains("--live"));
    let one = go(&n, d, &a, 1, &[("x", 5)], &[]).unwrap();
    go(&n, d, &slow, 1, &[("x", 6)], &[]).unwrap();
    // a certificate passing off a slow job's answer as live cannot exist: `ask` is bound to the proof
    assert!(slow.check(&n, &one.0).is_err());
    let ask = |n: &Network, j: &Job| n.call(0, &Msg::new(&format!("RESULTS zkp://net/{}", run::id(&j.vk))).with("until", "1")).unwrap();
    let count = |n: &Network, j: &Job| zkproto::ballot::count(n, j).map(|c| c.docs.len());
    // no result, not even its existence, is visible before the day ends
    assert!(ask(&n, &a).head == "425 OPEN" && ask(&n, &slow).head == "425 OPEN");
    assert!(count(&n, &a).unwrap_err().contains("released the next"));
    // the next day: yesterday's result is there, today's is not, the slow job is still closed
    let (n, at) = on_day(d, Some((&n, &at)), 1);
    let two = go(&n, d, &a, 2, &[("x", 7)], &[]).unwrap();
    let r = ask(&n, &a);
    assert!(r.head == "200 OK" && r.get("r0000").is_ok() && r.get("r0001").is_err() && r.get("more").is_err());
    assert!(ask(&n, &slow).head == "425 OPEN" && count(&n, &slow).unwrap_err().contains("still open"));
    assert_eq!(count(&n, &a).unwrap(), 1);
    // spend the note while the previous job runs; two successive jobs can draw on one live job but a note is still spent once
    let next = "take x\noutput x";
    assert!(open(&n, "early", next, Some("yavas"), false).is_err());
    let b = open(&n, "b", next, Some("live"), true).unwrap();
    assert_eq!(b.check(&n, &go(&n, d, &b, 1, &[], &one.1).unwrap().0).unwrap().1, vec![Fr::from(5)]);
    assert!(go(&n, d, &b, 2, &[], &two.1).unwrap_err().contains("you have no note"));
    let (n, at) = on_day(d, Some((&n, &at)), 2);
    let c = open(&n, "c", next, Some("live"), false).unwrap();
    assert!(go(&n, d, &c, 1, &[], &one.1).unwrap_err().contains("was spent"));
    go(&n, d, &c, 2, &[], &two.1).unwrap();
    assert_eq!((count(&n, &a).unwrap(), count(&n, &b).unwrap()), (2, 1));
    // after closing both are as before
    let (n, _) = on_day(d, Some((&n, &at)), 14);
    assert_eq!((count(&n, &a).unwrap(), count(&n, &slow).unwrap(), count(&n, &c).unwrap()), (2, 1, 1));
}

/// A balance is carried through ten jobs; the folder does not grow, old jobs are not carried.
#[test]
fn a_long_chain_carries_only_the_last_job() {
    let d = Dir(std::env::temp_dir().join(format!("zkp-chain-{}", std::process::id())));
    let _ = std::fs::remove_dir_all(&d.0);
    std::fs::create_dir(&d.0).unwrap();
    let d = &d.0;
    let open = |n: &Network, name: &str, src: &str, from: Option<&str>| { Job::open_from(n, &d.join(name), src, name, 1, &HashMap::new(), None, None, None, None, from.map(|f| d.join(f)).as_deref(), true)?; Job::load(n, &d.join(name)) };
    let (mut n, mut at) = on_day(d, None, 0);
    let mut j = open(&n, "i0", "give 100\nmark me", None).unwrap();
    let (mut doc, mut held) = go(&n, d, &j, 1, &[], &[]).unwrap();
    let step = "input y\ntake x\ngive x - 1\noutput y";
    let size = |p: &Path| -> u64 { fn go(p: &Path) -> u64 { std::fs::read_dir(p).unwrap().map(|e| { let e = e.unwrap(); if e.path().is_dir() { go(&e.path()) } else { e.metadata().unwrap().len() } }).sum() } go(p) };
    let mut sizes = vec![];
    for k in 1..=10u64 {
        (n, at) = on_day(d, Some((&n, &at)), k);
        j = open(&n, &format!("i{k}"), step, Some(&format!("i{}", k - 1))).unwrap();
        assert_eq!(d.join(format!("i{k}/from/line.txt")).exists(), k > 1);
        assert!(!d.join(format!("i{k}/from/from")).exists() && (k == 1 || !d.join(format!("i{k}/from/notes.txt")).exists()));
        (doc, held) = go(&n, d, &j, 1, &[("y", k)], &held).unwrap();
        assert_eq!(held[0].vals, vec![Fr::from(100 - k)]);
        sizes.push(size(&d.join(format!("i{k}"))));
    }
    assert!(sizes[9] < sizes[1] + 2000, "{sizes:?}"); // only key hashes are added
    assert_eq!(j.check(&n, &doc).unwrap().1, vec![Fr::from(10)]);
    // the transcripts of the older ones are not in the folder: the screen does not hide it
    assert!(j.describe().contains("of 9 older keys"), "{}", j.describe());

    // A checker needs the relays' approval of the history: relays also sign the result of a program with a made-up root, so looking at certificates is not enough.
    // no field of the approved history can be changed, an approval cannot be attached to another job
    let dir = d.join("i10");
    let with = |f: &str, t: &str| { let p = dir.join(f); let old = std::fs::read_to_string(&p).unwrap(); std::fs::write(&p, t).unwrap(); let r = Job::load(&n, &dir); std::fs::write(&p, old).unwrap(); r.map(|j| j.id) };
    let read = |f: &str| std::fs::read_to_string(d.join(f)).unwrap();
    let edit = |f: &str, k: &str, v: &str| with(f, &Msg::parse(&read(&format!("i10/{f}"))).unwrap().with(k, v).encode()).err().is_some_and(|e| e.contains("approving the previous job's history"));
    let line = Msg::parse(&read("i10/from/line.txt")).unwrap();
    for (k, v) in [("id", "ab".repeat(32)), ("root", fr(5u64.into())), ("exp", "60".into()), ("keys", "".into()), ("cert", line.get("cert").unwrap().split(',').take(2).collect::<Vec<_>>().join(","))] { assert!(edit("from/line.txt", k, &v), "{k}"); }
    for (k, v) in [("name", "x".to_string()), ("until", "3".into()), ("live", "0".into()), ("public", fr(5u64.into()))] { assert!(edit("from/job.txt", k, &v), "{k}"); }
    for e in [with("from/line.txt", &read("i9/from/line.txt")), with("from/program.zk", "take x\ngive x")] { assert!(e.unwrap_err().contains("approving the previous job's history")); }
    assert_eq!(with("from/line.txt", &line.encode()).unwrap(), j.id);
    // the signature is on the job itself: replacing `j`'s history with another chain changes the job too
    assert!(j.check(&n, &doc).is_ok());

    // a folder carrying its whole history without approval is the same job; when a job is opened from it the missing approvals are completed (i8 -> i9 -> i10)
    fn copy(a: &Path, b: &Path) { std::fs::create_dir_all(b).unwrap(); for e in std::fs::read_dir(a).unwrap() { let e = e.unwrap(); let to = b.join(e.file_name()); if e.path().is_dir() { copy(&e.path(), &to) } else { std::fs::copy(e.path(), to).unwrap(); } } }
    let (x, y) = (d.join("x9"), d.join("x10"));
    copy(&d.join("i9"), &x);
    copy(&dir, &y);
    for p in [&x, &y] { std::fs::remove_dir_all(p.join("from")).unwrap(); }
    copy(&d.join("i8"), &x.join("from"));
    copy(&x, &y.join("from"));
    assert_eq!(Job::load(&n, &y).unwrap().id, j.id);
    let (n, _) = on_day(d, Some((&n, &at)), 11);
    let z = open(&n, "z", step, Some("x10")).unwrap();
    assert!(d.join("z/from/line.txt").exists() && !d.join("z/from/from").exists());
    go(&n, d, &z, 1, &[("y", 11)], &held).unwrap();
    // approval is obtained with one relay down too: n-f are enough
    let few = Network { at: n.at.iter().enumerate().map(|(i, a)| if i == 0 { format!("127.0.0.1:{}", 1) } else { a.clone() }).collect(), ..n.clone() };
    open(&few, "three", step, Some("i10")).unwrap(); // one relay is down: n-f are enough
    assert!(d.join("three/from/line.txt").exists());
}

/// A relay does not approve a wrong history or a job that was not opened.
#[test]
fn relays_refuse_to_vouch_for_a_wrong_history() {
    use zkproto::link::Link;
    let d = Dir(std::env::temp_dir().join(format!("zkp-approve-{}", std::process::id())));
    let _ = std::fs::remove_dir_all(&d.0);
    std::fs::create_dir(&d.0).unwrap();
    let d = &d.0;
    let boss = key(40);
    let ls: Vec<_> = ALL.iter().map(|_| TcpListener::bind("127.0.0.1:0").unwrap()).collect();
    let at: Vec<_> = ls.iter().enumerate().map(|(i, l)| format!("{}@{}", hex(key(i).verifying_key().as_bytes()), l.local_addr().unwrap())).collect();
    let n = Network { start: zkproto::web::today(), ..Network::parse(&Network::text(1, 0, &at, &[hex(boss.verifying_key().as_bytes())]).unwrap()).unwrap() };
    let serve = |n: &Network, ls: Vec<TcpListener>| for (i, l) in ls.into_iter().enumerate() { let (n, log) = (n.clone(), d.join(format!("log{i}"))); std::thread::spawn(move || relay(n, key(i), &log, l).unwrap()); };
    serve(&n, ls);
    let open = |n: &Network, name: &str, src: &str, from: Option<&str>| Job::open_from(n, &d.join(name), src, name, 1, &HashMap::new(), None, None, Some(&boss), Some(5), from.map(|f| d.join(f)).as_deref(), true);
    let a = open(&n, "a", "give 100\nmark me", None).unwrap();
    let held = go(&n, d, &a, 1, &[], &[]).unwrap().1;
    // the next day, with the same logs
    let ls: Vec<_> = ALL.iter().map(|_| TcpListener::bind("127.0.0.1:0").unwrap()).collect();
    let n = Network { at: ls.iter().map(|l| l.local_addr().unwrap().to_string()).collect(), start: n.start - 1, ..n };
    serve(&n, ls);
    let b = open(&n, "b", "take x\ngive x", Some("a")).unwrap();
    go(&n, d, &b, 1, &[], &held).unwrap();
    let file = |f: &str| std::fs::read(d.join("b").join(f)).unwrap();
    let c = run::Claimed { program: run::id(&b.vk), until: b.until, nul: vec![], data: vec![], once: vec![] };
    let head = [vec![b.scope(), zkproto::ballot::live_tag()], vec![zk::tree(&b.from.as_ref().unwrap().1, None).0]].concat();
    let say = |permit: &str, head: &[Fr], files: &[(&str, Vec<u8>)]| -> String {
        let mut l = Link::dial(Box::new(std::net::TcpStream::connect(&n.at[0]).unwrap()), &n.id, &key(0).verifying_key()).unwrap();
        l.say(&Msg::new(&format!("LINE zkp://net/{}", c.program)).with("until", c.until.to_string()).with("data", frs(head)).with("permit", permit)).unwrap();
        let r = l.hear().unwrap();
        if r.head != "200 OK" { return r.head; }
        for (n, b) in files { for b in b.chunks(24 << 10) { if l.say(&Msg::new("PART").with("name", *n).with("b", hex(b))).is_err() { break; } } }
        let _ = l.say(&Msg::new("END"));
        l.hear().map_or("broken".into(), |r| r.head)
    };
    let p = b.permit.as_ref().unwrap().text();
    let all = || vec![("job.txt", file("job.txt")), ("program.zk", file("program.zk")), ("notes.txt", file("notes.txt")), ("from/job.txt", file("from/job.txt")), ("from/program.zk", file("from/program.zk"))];
    assert_eq!(say(&p, &head, &all()), "200 ACK");
    // no permit to open, showing someone else's permit or another head
    let other = a.permit.as_ref().unwrap().text();
    for (p, h) in [("-", &head[..]), (&other, &head), (&p, &[head[0], head[1], 5.into()]), (&p, &head[..2])] { assert_eq!(say(p, h, &all()), "403 NO_PERMIT"); }
    // a made-up note, an incomplete history, a right permit with another job's files
    let mut fake = all();
    let mut m = Msg::parse(std::str::from_utf8(&fake[2].1).unwrap()).unwrap();
    m.f.insert("data".into(), { let mut v = m.frs("data").unwrap(); *v.last_mut().unwrap() = 7.into(); frs(&v) });
    fake[2].1 = m.encode().into_bytes();
    assert_eq!(say(&p, &head, &fake), "403 BAD_JOB");
    for i in 0..5 { let mut v = all(); v.remove(i); assert_eq!(say(&p, &head, &v), "403 BAD_JOB", "{i}"); }
    let first = [("job.txt", std::fs::read(d.join("a/job.txt")).unwrap()), ("program.zk", std::fs::read(d.join("a/program.zk")).unwrap())];
    assert_eq!(say(&p, &head, &first), "403 BAD_JOB");
    // the memory limit
    let r = say(&p, &head, &[("garbage", vec![0; 9 << 20])]);
    assert!(r == "413 TOO_LONG" || r == "broken", "{r}");
    // the relays are still up
    assert_eq!(say(&p, &head, &all()), "200 ACK");
}
