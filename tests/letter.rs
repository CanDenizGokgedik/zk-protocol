//! Proofs without a server: request and answer files.
use ark_bn254::Fr;
use std::collections::HashMap;
use zkproto::{lang::{self, AGE}, letter::Request, list::List, setup::Setup, web::Card, wire::*};

const POLL: &str = "secret born\ninput choice\npublic last\nlist members\nmember card(id(me), born)\nassert choice >= 1 and choice <= last\noutput choice\nmark me";
fn list(v: u64) -> List { List::sign(&[77; 32], v, [(5, 1990), (6, 1991)].iter().map(|(k, b)| lang::card(lang::id(Fr::from(*k as u64)), &[*b])).collect()) }
fn card(sk: u64, born: u64, say: u64, q: &Request) -> Card { Card { sk: sk.into(), facts: vec![("born".into(), born)], list: Some(list(1)), typed: HashMap::from([("choice".into(), say)]), allow: Some(q.id()), hits: None, turns: None } }
fn why<T>(r: Result<T, String>) -> String { r.err().expect("should have been refused") }

#[test]
fn a_letter_is_answered_once_and_only_for_its_asker() {
    let (q, key) = Request::new("Local survey", POLL, vec![3.into()], Some(list(1)), None).unwrap();
    let q2 = Request::parse(&q.bytes()).unwrap();
    assert_eq!(q.id(), q2.id());
    let (a, b, again) = (q2.reply(&card(5, 1990, 2, &q)).unwrap(), q2.reply(&card(6, 1991, 2, &q)).unwrap(), q2.reply(&card(5, 1990, 3, &q)).unwrap());
    let r = q.check(&key, &[a.clone(), b.clone(), again.clone(), a.clone()]).unwrap();
    assert_eq!(r[0].as_ref().unwrap(), &[("choice".to_string(), Fr::from(2))]);
    assert!(r[1].is_ok());
    for x in &r[2..] { assert!(x.as_ref().unwrap_err().contains("already answered")); }
    // an invalid answer does not use up its owner's turn
    let inner = q.unseal(&key, &a).unwrap();
    let forge = |k: &str, v: String| q.seal(&inner.clone().with(k, v)).unwrap();
    let forged = forge("outs", fr(3.into()));
    let r = q.check(&key, &[forged, a.clone()]).unwrap();
    assert!(r[0].as_ref().unwrap_err().contains("invalid") && r[1].is_ok());
    let shift = q.seal(&inner.clone().with("marks", format!("{},{}", inner.get("marks").unwrap(), inner.get("outs").unwrap())).with("outs", "")).unwrap();
    for m in [shift, forge("marks", fr(9.into())), forge("proof", "00".into()), forge("proof", String::new()), Msg::default()] { assert!(q.check(&key, &[m]).unwrap()[0].is_err()); }
    // encryption: no mark, answer or proof is in the open, not a single byte can change, no other key opens it
    let open = a.encode();
    for k in ["marks", "outs", "proof"] { assert!(!open.contains(inner.get(k).unwrap()) && a.get(k).is_err()); }
    let b = a.get("box").unwrap();
    let flip = format!("{}{}", if b.starts_with('0') { "1" } else { "0" }, &b[1..]);
    for m in [a.clone().with("box", flip), a.clone().with("key", "00".repeat(32)), a.clone().with("key", "00"), a.clone().with("box", "")] { assert!(q.check(&key, &[m]).unwrap()[0].is_err()); }
    assert!(why(q.check(&[1; 32], std::slice::from_ref(&a))).contains("does not belong to this request") && q.unseal(&[1; 32], &a).is_err());
    // a new request with the same question is a separate request: an answer cannot be moved, even if its name is changed; marks cannot be linked either
    let (other, okey) = Request::new("Local survey", POLL, vec![3.into()], Some(list(1)), None).unwrap();
    assert!(why(other.check(&okey, std::slice::from_ref(&a)).unwrap().remove(0)).contains("another request"));
    assert!(why(other.check(&okey, &[a.clone().with("ask", other.id())]).unwrap().remove(0)).contains("could not open"));
    assert!(why(other.check(&okey, &[other.seal(&inner).unwrap()]).unwrap().remove(0)).contains("invalid")); // if A opens an answer and gives it to someone else as its own
    // a request with only the name changed (same key): someone in between cannot ask in their own name and pass the answer to the other
    let mut fake = q.clone();
    fake.name = "Someone else".into();
    let m = fake.reply(&card(5, 1990, 2, &fake)).unwrap();
    assert!(fake.check(&key, std::slice::from_ref(&m)).unwrap()[0].is_ok());
    let theirs = fake.unseal(&key, &m).unwrap();
    assert_ne!(theirs.get("marks").unwrap(), inner.get("marks").unwrap());
    assert!(why(q.check(&key, &[q.seal(&theirs).unwrap()]).unwrap().remove(0)).contains("invalid"));
}

#[test]
fn nothing_is_proved_without_consent_or_with_a_bad_request() {
    let (q, key) = Request::new("Landlord", AGE, vec![2008.into()], Some(list(2)), None).unwrap();
    let no = why(q.reply(&Card { allow: None, ..card(5, 1990, 0, &q) }));
    assert!(no.contains("Landlord") && no.contains("limit = 2008") && no.contains(&q.id()) && no.contains("very short"), "{no}");
    let mut asked = q.clone();
    asked.public = vec![1985.into()];
    assert!(why(asked.reply(&card(5, 1990, 0, &q))).contains("not consented")); // consent does not carry over to a changed condition
    assert!(why(asked.reply(&card(5, 1990, 0, &asked))).contains("you do not meet the condition"));
    assert!(why(q.reply(&card(7, 1990, 0, &q))).contains("not on the issuer's list"));
    // a personal or old list
    for l in [List::sign(&[78; 32], 1, vec![]), list(3)] { assert!(q.reply(&Card { list: Some(l), ..card(5, 1990, 0, &q) }).is_err()); }
    assert!(q.reply(&Card { list: None, ..card(5, 1990, 0, &q) }).is_err());
    assert!(q.check(&key, &[q.reply(&card(5, 1990, 0, &q)).unwrap()]).unwrap()[0].is_ok());
    // a damaged file: no crash, no silent acceptance
    let b = q.bytes();
    let head = b.windows(2).position(|w| w == b"\n\n").unwrap();
    for i in (0..head + 200).step_by(7) { let mut x = b.clone(); x[i] ^= 1; if let Ok(y) = Request::parse(&x) { assert_ne!(y.id(), q.id(), "{i}"); } }
    for n in [0, 10, head, head + 2, head + 100] { assert!(Request::parse(&b[..n]).is_err(), "{n}"); }
    let cut = Request::parse(&b[..b.len() - 1]).unwrap();
    assert!(why(cut.reply(&card(5, 1990, 0, &cut))).contains("key"));
    let twice = [&b[..head], b"\nz: 1", &b[head..]].concat();
    assert!(Request::parse(&twice).is_err());
    // a comment would not show on the consent screen
    let mut note = q.clone();
    note.l.text += " # hidden remark";
    assert!(why(Request::parse(&note.bytes())).contains("comment"));
    // a program needing relays or a ban list, an empty name, a program with comments
    for p in ["secret a\ngive a", "take a", "input a\ntally a 2", "list u\nmember card(id(me), 1)\nunbanned"] { assert!(Request::new("a", p, vec![], Some(list(1)), None).is_err(), "{p}"); }
    for n in ["", " ", "a\nb", &"a".repeat(201)] { assert!(Request::new(n, "secret a\nassert a == 1", vec![], None, None).is_err(), "{n:?}"); }
    assert!(Request::new("a", AGE, vec![1.into()], None, None).is_err() && Request::new("a", AGE, vec![], Some(list(1)), None).is_err());
}

#[test]
fn the_tool_carries_a_letter_from_start_to_end() {
    let d = std::env::temp_dir().join(format!("zkp-letter-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    let zkp = |a: &[&str]| { let o = std::process::Command::new(env!("CARGO_BIN_EXE_zkp")).current_dir(&d).args(a).output().unwrap(); (o.status.success(), String::from_utf8([o.stdout, o.stderr].concat()).unwrap()) };
    zkp(&["issuer", "issuer"]);
    let no = zkp(&["key", "a.key"]).1;
    assert!(zkp(&["enroll", "issuer", no.trim(), "1990"]).0);
    let (ok, t) = zkp(&["ask", "request", "age", "2008", "--name", "Flat for rent", "--issuer", "issuer"]);
    assert!(ok, "{t}");
    assert!(!zkp(&["ask", "x", "age", "2008", "--issuer", "issuer"]).0 && !zkp(&["ask", "x", "age", "2008", "once", "--name", "a", "--issuer", "issuer"]).0);
    // card file: works from another folder, a damaged card is neither written nor read, an option next to it takes precedence
    assert!(zkp(&["card", "me.card", "--key", "a.key", "--born", "1990", "--issuer", "issuer"]).0);
    assert!(!zkp(&["card", "k2", "--key", "none.key"]).0 && !zkp(&["card", "k2", "--born", "1990"]).0 && !d.join("k2").exists());
    std::fs::write(d.join("k3"), "allow 00\n").unwrap();
    assert!(zkp(&["reply", "request", "x", "--card", "k3"]).1.contains("damaged card file"));
    for f in ["me.card", "request.secret"] { assert_eq!(std::os::unix::fs::PermissionsExt::mode(&std::fs::metadata(d.join(f)).unwrap().permissions()) & 0o777, 0o600, "{f}"); }
    std::fs::create_dir(d.join("sub")).unwrap();
    std::fs::rename(d.join("me.card"), d.join("sub/me.card")).unwrap();
    let o = std::process::Command::new(env!("CARGO_BIN_EXE_zkp")).current_dir(d.join("sub")).args(["reply", "../request", "x", "--card", "me.card"]).output().unwrap();
    assert!(String::from_utf8(o.stderr).unwrap().contains("consent code"));
    let mut r = vec!["reply", "request", "answer", "--card", "sub/me.card"];
    let (ok, t) = zkp(&r);
    assert!(!ok && t.contains("Flat for rent") && !d.join("answer").exists());
    let code = t.rsplit("consent code: ").next().unwrap().trim().to_string();
    r.extend(["--allow", &code]);
    assert!(!zkp(&[&r[..], &["--born", "1991"]].concat()).0 && !d.join("answer").exists());
    assert!(zkp(&r).0);
    let (ok, t) = zkp(&["verify", "request", "answer"]);
    assert!(ok && t.contains("answer: valid"), "{t}");
    assert!(!zkp(&["verify", "request", "answer", "answer"]).0); // the same answer is not counted twice
    assert!(!zkp(&["verify", "request", "a.key"]).0);
    let _ = std::fs::remove_dir_all(&d);
}

/// An answer given with a jointly made key can be checked by a third person who does not trust the asker.
#[test]
fn a_reply_becomes_a_proof_for_everyone() {
    const ROOT: &str = "secret a\npublic b\nassert a * a == b\noutput y = a + 1\nmark me";
    let l = lang::Lang::parse(ROOT).unwrap();
    let made = |name: &str| { let mut s = Setup::new(&l).unwrap(); s.add(name).unwrap(); s.next().unwrap(); s.add(name).unwrap(); s };
    let (s, other) = (made("alice"), made("adam"));
    let who = |sk: u64, q: &Request| Card { sk: sk.into(), facts: vec![("a".into(), 7)], list: None, typed: HashMap::new(), allow: Some(q.id()), hits: None, turns: None };
    let (q, key) = Request::new("Landlord Ltd", ROOT, vec![49.into()], None, Some(&s)).unwrap();
    let reply = q.reply(&who(5, &q)).unwrap();
    let doc = q.publish(&key, &reply).unwrap();
    let open = Request::parse(&q.bytes()).unwrap(); // the third person's copy
    assert_eq!(open.confirm(&s, std::slice::from_ref(&doc)).unwrap()[0].as_ref().unwrap(), &[("y".to_string(), Fr::from(8))]);
    let two = q.publish(&key, &q.reply(&who(6, &q)).unwrap()).unwrap();
    let r = open.confirm(&s, &[doc.clone(), two, doc.clone(), reply.clone(), doc.clone().with("outs", fr(9.into())), doc.clone().with("ask", "00")]).unwrap();
    assert!(r[1].is_ok());
    for (x, w) in r[2..].iter().zip(["already answered", "not a certificate", "invalid", "another request"]) { assert!(x.as_ref().unwrap_err().contains(w), "{x:?}"); }
    // a certificate with another setup's key, or one the asker made alone, is no evidence for a third person
    assert!(why(open.confirm(&other, std::slice::from_ref(&doc))).contains("did not come from this setup"));
    let (alone, k) = Request::new("Landlord Ltd", ROOT, vec![49.into()], None, None).unwrap();
    let d = alone.publish(&k, &alone.reply(&who(5, &alone)).unwrap()).unwrap();
    assert!(why(alone.confirm(&s, &[d])).contains("did not come from this setup"));
    // an invalid answer is not published; no request is made with an unfinished setup
    assert!(why(q.publish(&key, &q.seal(&q.unseal(&key, &reply).unwrap().with("outs", fr(9.into()))).unwrap())).contains("invalid"));
    assert!(Request::new("Landlord Ltd", ROOT, vec![49.into()], None, Some(&Setup::new(&l).unwrap())).is_err());
    assert!(q.describe().contains("to others as evidence"));
}
