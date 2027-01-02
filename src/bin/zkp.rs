//! `zkp`: the tool that publishes and opens zkp:// addresses.
use ark_bn254::Fr;
use ark_ff::Zero;
use ark_std::UniformRand;
use std::{collections::{BTreeMap, HashMap}, fs, io::Write, net::TcpListener, os::unix::fs::OpenOptionsExt, path::{Path, PathBuf}, sync::Arc};
use ed25519_dalek::SigningKey;
use zkproto::{door::Limits, cash::{self, Cash, Purse}, gateway::Gateway, node::{self, Job, Network}, setup::Setup, lang::{self, card, Circuit, Lang, AGE, BAN_MARKS, BAN_SCOPES, MEMBER}, list::List, tally, letter, web::*, wire::*, zk};

const HELP: &str = "\
zkp - pages that ask for a proof

  zkp serve FOLDER SERVER:PORT [--issuer LIST] [--guards GUARDS]
                                                  publishes the folder at a zkp:// address
                                                  --guards: no page is served until its one-time entry record reaches the guards
  zkp get ADDRESS [CARD] [--allow CODE]           opens an address; if a proof is needed prints the condition and a consent
                                                  code, and shows the proof when called again with the code
  zkp browse [PORT] [CARD]                        local bridge for opening pages in a browser (with a consent screen)
      CARD:  --key FILE [--issuer LIST] [--born YEAR] [--with name=number,name=number]   (array: --with k=1,2,3)
             or --card FILE (options given next to it replace those on the card)
  zkp card FILE CARD                              writes these options to a card file; it holds the path of the identity, not the identity
  zkp forgive ADDRESS --key FILE                  allows proofs again for a site that banned one of your earlier visits
                                                  (if you know the ban was lifted; record: FILE.banned)
  zkp check PROGRAM.zk [name=number ..]           checks a program; with values, shows the result
  zkp answers FOLDER                              counts the answers given to one-time pages

  zkp visits FOLDER                               lists one-time entries by number; who they are is not known
  zkp ban FOLDER NUMBER                           keeps the owner of that visit away from pages that ask for `unbanned`
  zkp unban FOLDER NUMBER                         lifts the ban

So that a site's entry log is not lost (guards):
  zkp guard-key FOLDER                            prints the site's public key towards the guards
      guard file: zkp net GUARDS F SITE@SERVER:PORT GUARD@SERVER:PORT ..  (the site comes first; guard key: zkp relay-key)
  zkp guard GUARDS FILE LOG                       guard: keeps an encrypted copy of the site's entry log next to LOG
  zkp restore-site FOLDER GUARDS                  rebuilds a lost entry log from the guards (needs FOLDER/.zkp-key)

  zkp key FILE                                    makes a secret identity, prints the member number
  zkp issuer ISSUER                               new issuer: signing key and an empty list
  zkp enroll ISSUER MEMBER YEAR [NUMBER ..]       adds a member you have checked to the list
  zkp remove ISSUER MEMBER YEAR [NUMBER ..]       removes a member from the list
      LIST: ISSUER/list.txt. Only this file is given out; ISSUER/issuer.key is secret.

Without a server, with files (for example by e-mail):
  zkp ask REQUEST RULE .. --name NAME [--issuer LIST] [--setup FOLDER]
                                                  prepares a request file; NAME: who is asking and for what; RULE: age 2008, member or rule.zk name=number ..
  zkp reply REQUEST ANSWER [CARD] [--allow CODE]  shows the request; writes the answer when called again with the code
  zkp verify REQUEST ANSWER ..                    opens and checks answers; REQUEST.secret comes with the request you prepared
  zkp publish REQUEST ANSWER CERT                 turns an answer into a certificate that can be shown to anyone (meaningful if the request was made with --setup)
  zkp confirm FOLDER REQUEST CERT ..              checks a certificate as a third party; FOLDER: the setup transcript of the key

Without trusting a single server (relay network):
  zkp relay-key FILE                              makes a relay key, prints its public key
  zkp opener-key FILE                             makes a key for opening jobs, prints its public key
  zkp deal NET KEY > DEAL                         a relay's deal in the joint voting key (for sealed votes)
  zkp seal NET DEAL ..                            builds the file NET.seal from all the deals
  zkp net NET F KEY@SERVER:PORT .. [--openers KEY,..]
                                                  network file; withstands at most F malicious relays (n > 3F)
  zkp relay NET FILE LOG [--strict]               runs a relay; LOG must not be deleted
                                                  --strict: answers only once the other relays have the log number on disk (slower)
                                                  --copies: keeps encrypted copies of the others' logs next to LOG
  zkp restore NET FILE LOG                        rebuilds the files of a relay that lost its log from the copies at the others
  zkp setup FOLDER PROGRAM.zk                     starts making a key jointly; the folder goes from hand to hand
  zkp contribute FOLDER NAME                      adds your contribution and prints a receipt (take part in both phases)
  zkp setup-next FOLDER                           closes phase 1 and starts phase 2
  zkp audit FOLDER [RECEIPT ..]                   checks the setup from scratch and looks for the receipts
  zkp job NET JOB PROGRAM.zk --name NAME --weeks N [--opener FILE] [--votes N] [--setup FOLDER] [--issuer LIST] [--from PREVIOUS] [--live] [name=number ..]
                                                  opens a job (for example a vote); give the JOB folder to everyone
                                                  --from: the notes of job PREVIOUS are spent here (take); it must be closed or --live
                                                  --live: results are given out the day after they arrive, without waiting for closing
  zkp join NET JOB [CARD] [--allow CODE] [--direct]
                                                  takes part; prints the certificate signed by the relays
                                                  --direct: no entry relay; relays see your address together with your answer
      NOTES: --keep FILE (given to you, give)  --notes FILE,.. (you spend, take)
             --to ADDRESS,.. --sent FILE,.. (you send to others, send)
  zkp address FILE --key IDENTITY                 a one-time receiving address for a note; give it to the sender privately
  zkp receive NET JOB CERT SENT FILE --key IDENTITY
                                                  checks an incoming note and writes it to FILE.note
  zkp tally NET JOB [CERT ..] [--save FOLDER]     collects a closed job from the relays (or checks the given certificates) and counts

Private payments, TEST MONEY ONLY (the setup is not secure, anyone can mint fake money):
  zkp cash wallet WALLET [--fund N] [--plain]     a wallet; asks for a password (--plain: unencrypted). With N prints the account=commitment line for the network file
  zkp cash pass WALLET [--plain]                  changes or removes the password; a forgotten password cannot be recovered
  zkp cash key FILE                               makes a payment relay's key (or reads an existing one), prints its identity
  zkp cash net NET F IDENTITY@SERVER:PORT .. [--accounts A=C,..]
                                                  payment network; withstands at most F malicious relays (n > 3F)
  zkp cash relay NET FILE LOG [--strict]          payment relay; LOG must not be deleted (--strict: as above)
  zkp cash show NET WALLET                        balance, rights left, incoming payments
  zkp cash lock NET WALLET [--unit B]             sets collateral aside: eight rights of B, 2B, 4B .. 128B
  zkp cash bill NET WALLET                        a one-time payment request; give it to the payer
  zkp cash pay NET WALLET REQUEST AMOUNT CERT [--hurry]
                                                  pays; give CERT to the receiver privately. If interrupted, repeat the same command.
                                                  New collateral waits at most 6 hours, received money at most a day; --hurry does not wait
  zkp cash take NET WALLET CERT                   checks and receives an incoming payment; if it succeeds it is final
  zkp cash collect NET WALLET                     adds incoming payments to the account, opening one if there is none
  zkp cash free NET WALLET                        releases the remaining collateral
      --direct: no entry relay; relays see the network address together with the request
      --pass-file FILE (--new-pass-file for a new one): reads the password from the first line of a file instead of asking
      Do not go back to an old copy of a wallet: it forgets what you spent.

Rules live in FOLDER/.zkp, one per line:
  /page.html age 2008                   members born in 2008 or earlier
  /page.html member once                each member once
  /page.html prove rule.zk limit=5      a program you wrote yourself (language: README.md)
  Any of them may end with once or daily (once a day). age and member may end with `3 times` or `3 times daily`;
  a program of your own says `mark me times 3` instead and ends with once or daily.
A research prototype; it has not had a security audit.";

type R<T> = Result<T, String>;
fn read(p: &Path) -> R<Vec<u8>> { fs::read(p).map_err(|e| format!("{}: {e}", p.display())) }
/// Does not write over an existing file; a secret file is readable only by its owner.
fn create(p: &Path, b: &[u8], mode: u32) -> R<()> {
    fs::OpenOptions::new().write(true).create_new(true).mode(mode).open(p).and_then(|mut f| f.write_all(b)).map_err(|e| format!("{}: {e}", p.display()))
}
/// Can be repeated with the same content; does not write over other content.
fn once(p: &Path, t: &str) -> R<()> { if !p.exists() { return create(p, t.as_bytes(), 0o600); }
    if text(p)? == t { Ok(()) } else { Err(format!("{}: contains another note, not overwritten", p.display())) } }
fn me(opt: &HashMap<&str, &String>) -> R<Fr> { unfr(text(Path::new(opt.get("key").ok_or("--key is needed")?.as_str()))?.trim()).ok_or("damaged identity file".into()) }
/// The password: the first line of a file, or from the terminal without echo. Never on the command line: a value there shows in the process list and in the shell history.
fn secret(file: Option<&&String>, ask: &str, twice: bool) -> R<String> {
    if let Some(f) = file { return Ok(text(Path::new(f.as_str()))?.lines().next().unwrap_or("").to_string()); }
    let get = |q: String| rpassword::prompt_password(q).map_err(|_| "could not ask for the password (no terminal): give --pass-file FILE; use --plain to make a new wallet unencrypted".to_string());
    let p = get(format!("{ask}: "))?;
    if twice && get(format!("{ask}, again: "))? != p { return Err("the two passwords differ".into()); }
    Ok(p)
}
fn text(p: &Path) -> R<String> { String::from_utf8(read(p)?).map_err(|_| format!("{}: not text", p.display())) }
fn year(s: &str) -> R<u64> { s.parse().ok().filter(|y| (1..=9999).contains(y)).ok_or(format!("not a year: {s}")) }
fn num(s: &str) -> R<u64> { s.parse().map_err(|_| format!("not a number: {s}")) }
fn pair(s: &str) -> R<(String, u64)> { let (k, v) = s.split_once('=').ok_or(format!("expected name=number: {s}"))?; Ok((k.into(), num(v)?)) }
/// `name=number`, or `name=number,number,..` for an array
fn pairs(v: &[&str]) -> R<Vec<(String, u64)>> {
    let mut o = vec![];
    for s in v { match s.split_once('=') { Some((k, l)) if l.contains(',') => for (i, x) in l.split(',').enumerate() { o.push((format!("{k}#{i}"), num(x)?)); } _ => o.push(pair(s)?) } }
    Ok(o)
}
/// Values for a program; the same name cannot be given twice.
fn values(l: &Lang, v: &[&str]) -> R<HashMap<String, Fr>> {
    let v = pairs(v)?;
    let m: HashMap<_, _> = v.iter().map(|(k, x)| (k.clone(), Fr::from(*x))).collect();
    if m.len() < v.len() { return Err("the same value was given twice".into()); }
    l.spread(&m)
}
/// A list file, or the folder containing it
fn signer(f: &str) -> R<SigningKey> { Ok(SigningKey::from_bytes(&unhex(text(Path::new(f))?.trim()).and_then(|b| b.try_into().ok()).ok_or(format!("{f}: damaged key"))?)) }
fn list_at(p: &str) -> PathBuf { let p = PathBuf::from(p); if p.is_dir() { p.join("list.txt") } else { p } }
fn list(p: &Path) -> R<List> { list_file(p).map_err(|e| format!("{}: {e}", p.display())) }
fn rule(dir: &Path, w: &[&str]) -> R<Rule> {
    if let Some((w, n, day)) = match w { [w @ .., n, "times"] => Some((w, n, None)), [w @ .., n, "times", "daily"] => Some((w, n, Some("daily"))), _ => None } {
        if w.first() == Some(&"prove") { return Err("write `mark me times N` in the program, and once or daily here".into()); }
        let mut r = rule(dir, &[w, &[day.unwrap_or("once")]].concat())?;
        r.program += &format!(" times {n}"); // the built-in programs end with `mark me`
        Lang::parse(&r.program)?;
        return Ok(r);
    }
    let (w, once) = match w { [w @ .., "once"] => (w, Once::Ever), [w @ .., "daily"] => (w, Once::Day(0)), w => (w, Once::No) };
    let (program, public) = match w {
        ["member"] => (MEMBER.to_string(), HashMap::new()),
        ["age", y] => (AGE.to_string(), HashMap::from([("limit".into(), year(y)?.into())])),
        ["prove", f, rest @ ..] => { let t = text(&dir.join(f))?; let v = values(&Lang::parse(&t)?, rest)?; (t, v) }
        _ => return Err("rule not understood".into()),
    };
    Ok(Rule { program, public, once })
}
fn wallet(opt: &HashMap<&str, &String>) -> R<Option<Card>> {
    let Some(k) = opt.get("key") else { return if opt.is_empty() { Ok(None) } else { Err("a card needs --key".into()) } };
    let mut facts = opt.get("with").map_or(Ok(vec![]), |w| {
        // `a=5,k=1,2,3`: a number without a name continues the previous array
        let mut v: Vec<String> = vec![];
        for x in w.split(',') { match v.last_mut() { Some(l) if !x.contains('=') => { l.push(','); l.push_str(x); } _ => v.push(x.into()) } }
        pairs(&v.iter().map(|x| &x[..]).collect::<Vec<_>>())
    })?;
    if let Some(b) = opt.get("born") { facts.push(("born".into(), year(b)?)); }
    Ok(Some(Card { sk: unfr(text(Path::new(k.as_str()))?.trim()).ok_or("damaged identity file")?, typed: facts.iter().cloned().collect(), facts,
        list: opt.get("issuer").map(|p| list(&list_at(p))).transpose()?, allow: opt.get("allow").map(|a| a.to_string()), hits: Some(format!("{k}.ban").into()), turns: Some(format!("{k}.turns").into()) }))
}
/// Changes the list, raises its version and signs it again. A half-written file is never visible.
fn change(d: &str, f: impl FnOnce(&mut Vec<Fr>) -> R<()>) -> R<()> {
    let d = Path::new(d);
    let key = unhex(text(&d.join("issuer.key"))?.trim()).and_then(|b| b.try_into().ok()).ok_or("issuer.key is damaged")?;
    let mut l = list(&d.join("list.txt"))?;
    f(&mut l.leaves)?;
    let new = List::sign(&key, l.version + 1, l.leaves);
    if new.issuer != l.issuer { return Err("issuer.key is not the key of this list".into()); }
    let tmp = d.join(".list.tmp");
    fs::write(&tmp, new.text()).and_then(|_| fs::rename(&tmp, d.join("list.txt"))).map_err(|e| e.to_string())?;
    println!("{} members, version {}", new.alive(), new.version);
    Ok(())
}
fn leaf(who: &str, facts: &[&str]) -> R<Fr> {
    if !(1..=8).contains(&facts.len()) { return Err("a member needs 1-8 facts; the first is the birth year".into()); }
    year(facts[0])?;
    Ok(card(unfr(who).ok_or("damaged member number")?, &facts.iter().map(|f| num(f)).collect::<R<Vec<_>>>()?))
}
fn short<'a>(l: &'a Lang, v: impl Iterator<Item = &'a String>) -> String { l.grouped(v).into_iter().map(|(k, a)| a.map_or(k.to_string(), |a| format!("{k}[{}]", a.1))).collect::<Vec<_>>().join(" ") }
fn check(f: &str, given: &[&str]) -> R<()> {
    let l = Lang::parse(&text(Path::new(f))?)?;
    let c = Circuit::empty(l.clone());
    println!("program {}\n{} constraints; secret: {}; asked from the user: {}; public: {}; sent to the site in the clear: {}; marks: {}{}", l.id(), c.size()?, l.secrets.join(" "),
        short(&l, l.inputs.iter().map(|x| &x.0)), short(&l, l.publics.iter()) + if l.wide { " (many: their hash enters the proof)" } else { "" }, l.outputs.join(" "), l.marks, if l.turns > 0 { format!(" (up to {} entries per person)", l.turns) } else { String::new() });
    if given.is_empty() { return Ok(()); }
    let c = Circuit::trial(l.clone(), values(&l, given)?)?;
    if l.members > 0 { println!("(trial: you were assumed to be in the list with these facts)"); }
    if !l.takes.is_empty() { println!("(trial: you were assumed to have notes with these values)"); }
    println!("the conditions hold");
    for (n, o) in l.outputs.iter().zip(&c.x.outs) { println!("{n} = {o}"); }
    for v in c.given()?.iter().map(|n| ("note to you", &n.vals)).chain(c.sent()?.iter().map(|n| ("sent note", &n.vals))) { println!("{}: {}", v.0, v.1.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")); }
    Ok(())
}

fn site_key(dir: &Path) -> R<[u8; 32]> { unhex(text(&dir.join(".zkp-key"))?.trim()).and_then(|b| b.try_into().ok()).ok_or(".zkp-key is damaged".into()) }
fn rules(dir: &Path) -> R<HashMap<String, Rule>> {
    let (mut rules, rf) = (HashMap::new(), dir.join(".zkp"));
    for l in if rf.exists() { text(&rf)? } else { String::new() }.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')) {
        let w: Vec<_> = l.split_whitespace().collect();
        if rules.insert(w[0].to_string(), rule(dir, &w[1..]).map_err(|e| format!("{l}: {e}"))?).is_some() { return Err(format!("two rules: {}", w[0])); }
    }
    Ok(rules)
}
/// The site's one-time visits, in order of arrival
fn used(dir: impl AsRef<Path>) -> R<Vec<String>> { let f = dir.as_ref().join(".zkp-used"); if !f.exists() { return Err(format!("{}: does not exist", f.display())); } zkproto::chain::lines(&f).map(|v| v.into_iter().map(|l| l.trim_end().to_string()).collect()).map_err(|e| e.to_string()) } // on a site with guards, lines are padded with spaces
/// Bans visit number `no` in the log, or lifts its ban. A running site reads the file by itself.
fn ban(dir: &Path, no: &str, on: bool) -> R<()> {
    let used = used(dir)?;
    let line = num(no)?.checked_sub(1).and_then(|i| used.get(i as usize)).ok_or("no such visit")?;
    let site = x25519_dalek::PublicKey::from(&x25519_dalek::StaticSecret::from(site_key(dir)?)).to_bytes();
    let b = Ban::from_used(&site, line, today()).ok_or("the page and day of this line could not be found")?;
    let (f, rules) = (dir.join(".zkp-bans"), rules(dir)?);
    let mut v = Ban::list(&if f.exists() { text(&f)? } else { String::new() }).ok_or(".zkp-bans is damaged")?;
    let had = v.contains(&b);
    v.retain(|x| *x != b);
    if on {
        if !rules.get(&b.path).and_then(|r| Lang::parse(&r.program).ok()).is_some_and(|l| l.bannable()) { return Err(format!("{}: for its visits to be bannable, the first mark of the page's program must be `mark me`", b.path)); }
        v.push(b);
        let kinds: std::collections::HashSet<_> = v.iter().map(|x| x.text().replace(&fr(x.mark), "")).collect();
        if v.len() > BAN_MARKS || kinds.len() > BAN_SCOPES { return Err(format!("the ban list is full: at most {BAN_MARKS} visits and {BAN_SCOPES} separate pages and days")); }
    } else if !had { return Err("this visit is not banned".into()); }
    let tmp = dir.join(".zkp-bans.tmp");
    fs::write(&tmp, v.iter().map(|x| x.text() + "\n").collect::<String>()).and_then(|_| fs::rename(&tmp, &f)).map_err(|e| e.to_string())?;
    println!("visits banned: {}", v.len());
    if on && !rules.values().any(|r| Lang::parse(&r.program).is_ok_and(|l| l.unbanned)) { println!("WARNING: no page's program has an unbanned line; the ban changes nothing yet"); }
    Ok(())
}
fn new_key(dir: &Path) -> R<[u8; 32]> {
    let kf = dir.join(".zkp-key");
    if !kf.exists() { create(&kf, hex(&rand::random::<[u8; 32]>()).as_bytes(), 0o600)?; }
    site_key(dir)
}
fn serve(dir: &Path, at: &str, issuer: Option<&String>, guards: Option<&String>) -> R<()> {
    let (key, rules, log) = (new_key(dir)?, rules(dir)?, dir.join(".zkp-used"));
    let mut site = Site::new(key, dir, rules, issuer.map(|i| list_at(i)).as_deref(), &dir.join(".zkp-keys"), Some(&log)).and_then(|s| s.with_bans(&dir.join(".zkp-bans"))).map_err(|e| e.to_string())?;
    if let Some(f) = guards {
        let net = network(f)?;
        let l = TcpListener::bind(&net.at[0]).map_err(|e| format!("{}: {e}", net.at[0]))?;
        site = site.with_guards(net, &log, l)?;
    }
    let site = Arc::new(site);
    let l = TcpListener::bind(at).map_err(|e| format!("{at}: {e}"))?;
    println!("zkp://{}@{}/", site.id(), l.local_addr().map_err(|e| e.to_string())?);
    site.serve(l);
    Ok(())
}
/// The network file; with the joint voting key if `NET.seal` is next to it
fn network(f: &str) -> R<Network> { let n = Network::parse(&text(Path::new(f))?)?; let s = format!("{f}.seal"); if Path::new(&s).exists() { n.sealed(&text(Path::new(&s))?).map_err(|e| format!("{s}: {e}")) } else { Ok(n) } }
/// Sealed job: `--opener` (the key of whoever opened the job or, once their time is up, of the day's opener or relay) counts and writes `count.txt`; others check that file from scratch.
fn sealed_tally(net: &Network, j: &Job, name: &str, dir: &Path, key: Option<SigningKey>, docs: &[&str]) -> R<()> {
    let f = dir.join("count.txt");
    let rec = match key {
        Some(k) => { let (r, silent) = tally::run(net, j, &k, &f)?; for (i, e) in silent { eprintln!("relay {i} gave no share: {e}"); } r }
        None if f.exists() => tally::Record::parse(&text(&f)?, j)?,
        None => return Err("the votes are sealed: whoever opened the job counts them (--opener); if they do not within 7 days, the turn passes to another opener or relay each day. Then put their count.txt in the job folder and repeat this command".into()),
    };
    let n = rec.check(net, j)?;
    for d in docs {
        let c = Msg::parse(&text(Path::new(d))?).ok_or("not a certificate".to_string()).and_then(|m| zkproto::run::check(&net.p, &m))?;
        if rec.votes.iter().any(|v| v.1.c == c) { println!("{d}: counted"); } else { return Err(format!("{d}: this vote is NOT in the count")); }
    }
    println!("{}\n{} votes; proofs and opening shares checked", j.name, rec.votes.len());
    for (i, k) in n.iter().enumerate() { println!("{k}\t{name}={}", i + 1); }
    Ok(())
}
fn ask_key(f: &str) -> R<[u8; 32]> { unhex(text(Path::new(&format!("{f}.secret")))?.trim()).and_then(|b| b.try_into().ok()).ok_or(format!("{f}.secret is damaged")) }
fn letters(fs: &[&str]) -> R<Vec<Msg>> { fs.iter().map(|r| Ok(Msg::parse(&text(Path::new(r))?).unwrap_or_default())).collect() }
/// Results of a check; if any is invalid the command ends with an error.
fn results(rs: &[&str], r: Vec<R<Vec<(String, Fr)>>>) -> R<()> {
    let (mut bad, mut n) = (0, BTreeMap::new());
    for (r, x) in rs.iter().zip(r) {
        match x {
            Ok(v) => { let t = v.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(" "); println!("{r}: valid {t}"); if !t.is_empty() { *n.entry(t).or_insert(0) += 1; } }
            Err(e) => { println!("{r}: {e}"); bad += 1; }
        }
    }
    if rs.len() > 1 { println!("{} valid, {bad} invalid", rs.len() - bad); for (t, k) in n { println!("{k}\t{t}"); } }
    if bad > 0 { return Err("there are invalid answers".into()); }
    Ok(())
}
/// Lines of a card file: option name and value
const CARD: [&str; 4] = ["key", "issuer", "born", "with"];
fn go(a: &[String]) -> R<()> {
    let (mut pos, mut opt, mut it, mut direct, mut live, mut hurry, mut plain, mut strict, mut copies) = (vec![], HashMap::new(), a.iter(), false, false, false, false, false, false);
    while let Some(x) = it.next() {
        match x.strip_prefix("--") {
            Some("direct") => direct = true,
            Some("strict") => strict = true,
            Some("copies") => copies = true,
            Some("live") => live = true,
            Some("hurry") => hurry = true,
            Some("plain") => plain = true,
            Some(k) if ["key", "born", "issuer", "with", "allow", "name", "weeks", "setup", "save", "opener", "openers", "votes", "from", "keep", "notes", "to", "sent", "card", "fund", "accounts", "tick", "unit", "guards", "pass-file", "new-pass-file"].contains(&k) => { opt.insert(k, it.next().ok_or(format!("{x} needs a value"))?); }
            Some(_) => return Err(format!("unknown option: {x}")),
            None => pos.push(x.as_str()),
        }
    }
    let saved: Vec<(String, String)> = match opt.remove("card") { None => vec![], Some(f) => text(Path::new(f))?.lines().map(|l| l.split_once(' ').filter(|(k, _)| CARD.contains(k)).map(|(k, v)| (k.into(), v.into())).ok_or(format!("{f}: damaged card file"))).collect::<R<_>>()? };
    for (k, v) in &saved { opt.entry(k.as_str()).or_insert(v); }
    match pos[..] {
        ["card", f] => {
            wallet(&opt)?.ok_or("--key is needed")?; // a damaged card is not written
            let mut t = String::new();
            for k in CARD { if let Some(v) = opt.get(k) {
                // so that the card can be used from another folder too
                let v = if ["key", "issuer"].contains(&k) { fs::canonicalize(v).map_err(|e| format!("{v}: {e}"))?.to_str().ok_or("the path is not UTF-8")?.to_string() } else { v.to_string() };
                if v.contains('\n') { return Err("a value contains a line break".into()); }
                t += &format!("{k} {v}\n");
            } }
            create(Path::new(f), t.as_bytes(), 0o600)?;
        }
        ["key", f] => {
            let sk = Fr::rand(&mut rand::rngs::OsRng);
            create(Path::new(f), fr(sk).as_bytes(), 0o600)?;
            println!("{}", fr(lang::id(sk)));
        }
        ["issuer", d] => {
            let d = Path::new(d);
            fs::create_dir(d).map_err(|e| format!("{}: {e}", d.display()))?;
            let key: [u8; 32] = rand::random();
            create(&d.join("issuer.key"), hex(&key).as_bytes(), 0o600)?;
            let l = List::sign(&key, 0, vec![]);
            create(&d.join("list.txt"), l.text().as_bytes(), 0o644)?;
            println!("issuer ready: {}", hex(&l.issuer));
        }
        ["enroll", d, who, ref facts @ ..] => {
            let leaf = leaf(who, facts)?;
            change(d, |v| {
                if v.contains(&leaf) { return Err("already enrolled".into()); }
                if v.len() == 1 << zk::DEPTH { return Err("the list is full".into()); } // a deleted place is not reused: it would show whom the new member replaced
                v.push(leaf);
                Ok(())
            })?
        }
        ["remove", d, who, ref facts @ ..] => {
            let leaf = leaf(who, facts)?;
            change(d, |v| {
                *v.iter_mut().find(|x| **x == leaf).ok_or("no such entry")? = Fr::zero();
                Ok(())
            })?
        }
        ["relay-key" | "opener-key", f] => {
            let k: [u8; 32] = rand::random();
            create(Path::new(f), hex(&k).as_bytes(), 0o600)?;
            println!("{}", hex(SigningKey::from_bytes(&k).verifying_key().as_bytes()));
        }
        ["net", file, f, ref relays @ ..] => {
            let t = Network::text(num(f)? as usize, today(), &relays.iter().map(|r| r.to_string()).collect::<Vec<_>>(), &opt.get("openers").map_or(vec![], |o| o.split(',').map(String::from).collect()))?;
            create(Path::new(file), t.as_bytes(), 0o644)?;
            println!("network {}", Network::parse(&t)?.id);
            if !opt.contains_key("openers") { println!("WARNING: no --openers, anyone can open jobs; someone could fill the relays and stop votes"); }
        }
        // An existing key is reused: the identity line can always be produced from it again.
        ["cash", "key", f] => {
            if !Path::new(f).exists() { create(Path::new(f), hex(&rand::random::<[u8; 32]>()).as_bytes(), 0o600)?; }
            println!("{}", zkproto::attest::card(&signer(f)?));
        }
        ["cash", "wallet", f] => {
            if Path::new(f).exists() { return Err(format!("{f}: already exists")); }
            let pass = if plain { None } else { Some(secret(opt.get("pass-file"), "new password", true)?) };
            if let Some(a) = Purse::create_with(Path::new(f), opt.get("fund").map_or(Ok(0), |n| num(n))?, pass.as_deref())? { println!("{a}"); }
        }
        ["cash", "pass", f] => {
            let old = if cash::sealed(Path::new(f))? { Some(secret(opt.get("pass-file"), "current password", false)?) } else { None };
            let new = if plain { None } else { Some(secret(opt.get("new-pass-file"), "new password", true)?) };
            Purse::repass(Path::new(f), old.as_deref(), new.as_deref())?;
            println!("{}", if plain { "WARNING: the wallet is no longer encrypted" } else { "password changed; old copies of the file still open with the old password" });
        }
        ["cash", "net", file, f, ref relays @ ..] => {
            let t = Cash::text(num(f)? as usize, today(), &relays.iter().map(|r| r.to_string()).collect::<Vec<_>>(), &opt.get("accounts").map_or(vec![], |o| o.split(',').map(String::from).collect()))?;
            create(Path::new(file), t.as_bytes(), 0o644)?;
            println!("payment network {}\nTEST MONEY ONLY: the setup is not secure and nobody checks the initial balances", Cash::parse(&t)?.net.id);
        }
        ["cash", "relay", net, key, log] => {
            let (c, k) = (Cash::parse(&text(Path::new(net))?)?, signer(key)?);
            let i = c.net.p.keys.iter().position(|x| *x == k.verifying_key()).ok_or("this key is not in the network file")?;
            let l = TcpListener::bind(&c.net.at[i]).map_err(|e| format!("{}: {e}", c.net.at[i]))?;
            println!("payment relay {i}: {} (test money only)", c.net.at[i]);
            cash::relay_with(c, k, Path::new(log), l, Limits { strict, copies, ..Limits::default() })?;
        }
        ["restore", net, key, log] => {
            let (t, k) = (text(Path::new(net))?, signer(key)?);
            let (n, votes) = match Cash::parse(&t) { Ok(c) => (c.net, false), Err(_) => (Network::parse(&t)?, true) };
            let files = zkproto::copy::files(Path::new(log), votes);
            for (f, (j, n)) in files.iter().zip(zkproto::copy::restore(&n, &k, &files)?) { println!("{}: {n} records, from the copy at relay {j}", f.display()); }
            println!("Now start the relay. If the copy is incomplete the others show it and the relay stays silent.");
        }
        ["cash", what, net, purse, ref rest @ ..] => {
            let c = Cash::parse(&text(Path::new(net))?)?;
            // passed on when --pass-file is given, so that an unencrypted file is refused
            let pass = if opt.contains_key("pass-file") || cash::sealed(Path::new(purse))? { Some(secret(opt.get("pass-file"), "password", false)?) } else { None };
            let mut w = Purse::open_with(Path::new(purse), &c, pass.as_deref())?;
            w.direct = direct;
            if let ("pay", [_, _, out]) = (what, rest) { if Path::new(out).exists() { return Err(format!("{out}: already exists, not overwritten")); } }
            let done = (|| -> R<()> {
            w.sync(&c)?;
            match (what, rest) {
                ("show", []) => print!("{}", w.show()),
                ("lock", []) => println!("{} units of collateral set aside", w.lock(&c, opt.get("unit").map_or(Ok(1), |n| num(n))?)?),
                ("bill", []) => println!("{}", w.bill(&c)?),
                ("pay", [bill, amount, out]) => { let m = w.pay(&c, bill, num(amount)?, hurry)?; create(Path::new(out), m.iter().map(Msg::encode).collect::<String>().as_bytes(), 0o600)?; println!("paid ({} parts); give the file {out} to the receiver privately", m.len()); }
                ("take", [f]) => println!("{} units received; the payment is final", w.take(&c, &text(Path::new(f))?.split_terminator("\n\n").map(Msg::parse).collect::<Option<Vec<_>>>().ok_or(format!("{f}: damaged certificate"))?)?),
                ("collect", []) => println!("{} units added to the account", w.collect(&c)?),
                ("free", []) => println!("{} units returned", w.free(&c)?),
                _ => return Err(HELP.into()),
            }
            Ok(()) })();
            done.map_err(|e| if !direct && e.contains(cash::FEW) { format!("{e}\nThe entry relay is not asked for approval, so almost all of the others must be up. Try again later or add --direct: relays then see the network address together with the request.") } else { e })?;
        }
        ["deal", net, key] => print!("{}", network(net)?.deal(&signer(key)?)?.text()),
        ["seal", net, ref deals @ ..] => {
            let mut t = deals.iter().map(|d| text(Path::new(d))).collect::<R<Vec<_>>>()?;
            let from = |t: &String| t.split(' ').nth(1).and_then(|x| x.parse::<usize>().ok());
            t.sort_by_key(from);
            Network::parse(&text(Path::new(net))?)?.sealed(&t.concat())?;
            create(Path::new(&format!("{net}.seal")), t.concat().as_bytes(), 0o644)?;
            println!("joint voting key ready: {net}.seal; give it out with the network file and restart the relays");
        }
        ["relay", net, key, log] => {
            let net = network(net)?;
            let k = signer(key)?;
            let i = net.p.keys.iter().position(|x| *x == k.verifying_key()).ok_or("this key is not in the network file")?;
            let l = TcpListener::bind(&net.at[i]).map_err(|e| format!("{}: {e}", net.at[i]))?;
            println!("relay {i}: {}", net.at[i]);
            node::relay_with(net, k, Path::new(log), l, Limits { strict, copies, ..Limits::default() })?;
        }
        ["job", net, dir, f, ref public @ ..] => {
            let net = network(net)?;
            let public = values(&Lang::parse(&text(Path::new(f))?)?, public)?;
            let list = opt.get("issuer").map(|p| list(&list_at(p))).transpose()?;
            let j = Job::open_from(&net, Path::new(dir), &text(Path::new(f))?, opt.get("name").ok_or("--name is needed")?, num(opt.get("weeks").ok_or("--weeks is needed")?)?, &public, list, opt.get("setup").map(|d| Path::new(d.as_str())), opt.get("opener").map(|f| signer(f)).transpose()?.as_ref(), opt.get("votes").map(|v| num(v)).transpose()?, opt.get("from").map(|d| Path::new(d.as_str())), live)?;
            println!("{}\nconsent code: {}", j.describe(), j.id);
        }
        ["setup", d, f] => {
            let (d, l) = (Path::new(d), Lang::parse(&text(Path::new(f))?)?);
            let s = Setup::new(&l)?;
            fs::create_dir(d).map_err(|e| format!("{}: {e}", d.display()))?;
            create(&d.join("program.zk"), l.text.as_bytes(), 0o644)?;
            s.save(d)?;
            println!("ready; now at least one person: zkp contribute {} NAME", d.display());
        }
        ["contribute", d, name] => {
            let mut s = Setup::load(&Lang::parse(&text(&Path::new(d).join("program.zk"))?)?, Path::new(d))?;
            let r = s.add(name)?;
            s.save(Path::new(d))?;
            println!("you took part in phase {}. Your receipt, keep it: {}", 1 + s.turned as u8, r.receipt());
        }
        ["setup-next", d] => {
            let mut s = Setup::load(&Lang::parse(&text(&Path::new(d).join("program.zk"))?)?, Path::new(d))?;
            s.next()?;
            s.save(Path::new(d))?;
            println!("phase 2 started; everyone once more: zkp contribute {d} NAME");
        }
        ["audit", d, ref receipts @ ..] => {
            let d = Path::new(d);
            let l = Lang::parse(&text(&d.join("program.zk"))?)?;
            let s = Setup::load(&l, d)?;
            // in a job folder, the key that was checked must be the key the job uses
            if d.join("job.txt").exists() {
                let vk = Msg::parse(&text(&d.join("job.txt"))?).and_then(|m| unhex(m.get("vk").ok()?)).ok_or("job.txt is damaged")?;
                if vk != s.vk()? { return Err("the transcript is not for this job's key".into()); }
            }
            for (k, v) in [(1, &s.one), (2, &s.two)] { for x in v { println!("phase {k}: {}  {}", x.name, x.receipt()); } }
            println!("the points match the transcript; names that took part in both phases: {}", s.both().join(", "));
            for r in receipts { if !s.one.iter().chain(&s.two).any(|x| x.receipt() == *r) { return Err(format!("this receipt is NOT in the transcript: {r}")); } println!("receipt in the transcript: {r}"); }
            s.done()?;
            println!("nobody verifies the names: hear from someone you trust that they found their own receipt here");
        }
        ["join", net, dir] => {
            let (net, dir) = (network(net)?, Path::new(dir));
            let j = Job::load(&net, dir)?;
            let card = wallet(&opt)?.ok_or(format!("{}\n--key is needed to take part", j.describe()))?;
            let held = opt.get("notes").map_or(Ok(vec![]), |f| f.split(',').map(|f| text(Path::new(f))).collect::<R<Vec<_>>>())?.concat().lines().map(|l| lang::Note::parse(l).ok_or("damaged note file".to_string())).collect::<R<Vec<_>>>()?;
            let to = opt.get("to").map_or(Ok(vec![]), |a| a.split(',').map(|a| lang::address_parse(a).ok_or(format!("damaged address, it may be mistyped: {a}"))).collect::<R<Vec<_>>>())?;
            let mut keep = |n: &[lang::Note], s: &[lang::Sent]| {
                let files: Vec<_> = opt.get("sent").map_or(vec![], |f| f.split(',').collect());
                if files.len() != s.len() { return Err(format!("this job sends {} notes; name a file for each receiver: --sent FILE,..", s.len())); }
                for (f, s) in files.iter().zip(s) { once(Path::new(f), &(s.text() + "\n"))?; }
                if n.is_empty() { return Ok(()); }
                let f = Path::new(opt.get("keep").ok_or("this job gives you a private note; name the file to keep it in: --keep FILE")?.as_str());
                let t: String = n.iter().map(|n| n.text() + "\n").collect();
                once(f, &t)
            };
            print!("{}", j.join_with(&net, &card, &read(&dir.join("key.pk"))?, direct, &held, &to, &mut keep)?.encode());
        }
        ["address", f] => {
            let me = me(&opt)?;
            let blind = Fr::rand(&mut rand::rngs::OsRng);
            create(Path::new(f), fr(blind).as_bytes(), 0o600)?;
            println!("{}", lang::address_text(lang::address(me, blind)));
        }
        ["receive", net, dir, doc, sent, addr] => {
            let net = network(net)?;
            let j = Job::load(&net, Path::new(dir))?;
            let blind = unfr(text(Path::new(addr))?.trim()).ok_or(format!("{addr}: not an address file"))?;
            let sent = lang::Sent::parse(text(Path::new(sent))?.trim()).ok_or(format!("{sent}: not a sent-note file"))?;
            let n = j.receive(&net, &Msg::parse(&text(Path::new(doc))?).ok_or("not a certificate")?, &sent, me(&opt)?, blind)?;
            if j.makers.is_none() { eprintln!("WARNING: one person made this job's key and can make up notes"); }
            // an address is for one use: the note is always written to the same file, a second note cannot go there
            let f = format!("{addr}.not");
            once(Path::new(&f), &(n.text() + "\n")).map_err(|e| format!("a note already arrived at this address, do not accept a second one: {e}"))?;
            println!("note received: {f}\nvalues: {}\ncan be spent until week {}, in a job that takes notes from the job \"{}\"", n.vals.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(", "), n.exp, j.name);
        }
        ["tally", net, dir, ref docs @ ..] => {
            let net = network(net)?;
            let j = Job::load(&net, Path::new(dir))?;
            if let Some((n, _)) = &j.l.tally { return sealed_tally(&net, &j, n, Path::new(dir), opt.get("opener").map(|f| signer(f)).transpose()?, docs); }
            let mut good = vec![];
            for d in docs {
                match text(Path::new(d)).and_then(|t| Msg::parse(&t).ok_or("not a certificate".into())).and_then(|m| j.check(&net, &m).map(|_| m)) { Ok(m) => good.push(m), Err(e) => eprintln!("not counted, {d}: {e}") }
            }
            if docs.is_empty() {
                let c = zkproto::ballot::count(&net, &j)?;
                for (i, e) in &c.silent { eprintln!("relay {i} not counted: {e}"); }
                if j.live && net.week() <= j.until { eprintln!("the job is still running: this is the interim result up to the end of yesterday"); }
                if c.half > 0 { eprintln!("WARNING: signatures are missing for {} votes, they were not counted{}", c.half, if c.silent.is_empty() { ": their owners could not get a certificate" } else { "; count again once the relays that did not answer are up" }); }
                good = c.docs;
            }
            if let Some(d) = opt.get("save") {
                fs::create_dir(d.as_str()).map_err(|e| format!("{d}: {e}"))?;
                for (i, m) in good.iter().enumerate() { create(&Path::new(d.as_str()).join(format!("{:05}.txt", i + 1)), m.encode().as_bytes(), 0o644)?; }
            }
            println!("{}", j.name);
            for (a, k) in j.tally(&net, &good)? { println!("{k}\t{a}"); }
        }
        ["check", f, ref v @ ..] => check(f, v)?,
        ["answers", d] => {
            let mut n = BTreeMap::new();
            for l in used(d)? { if let Some((_, a)) = l.split_once(' ') { *n.entry(a.to_string()).or_insert(0u64) += 1; } }
            for (a, k) in n { println!("{k}\t{a}"); }
        }
        ["visits", d] => for (i, l) in used(d)?.iter().enumerate() { println!("{}\t{}", i + 1, l.split_once(' ').map_or("", |x| x.1)); },
        ["ban", d, no] => ban(Path::new(d), no, true)?,
        ["unban", d, no] => ban(Path::new(d), no, false)?,
        ["serve", d, at] => serve(Path::new(d), at, opt.get("issuer").copied(), opt.get("guards").copied())?,
        ["guard-key", d] => println!("{}", hex(zkproto::guard::key(&new_key(Path::new(d))?).verifying_key().as_bytes())),
        ["guard", net, key, log] => {
            let (net, k) = (network(net)?, signer(key)?);
            let i = net.p.keys.iter().position(|x| *x == k.verifying_key()).ok_or("this key is not in the guard file")?;
            let l = TcpListener::bind(&net.at[i]).map_err(|e| format!("{}: {e}", net.at[i]))?;
            println!("guard {i}: {}", net.at[i]);
            zkproto::guard::run(net, k, Path::new(log), l)?;
        }
        ["restore-site", d, net] => {
            let f = Path::new(d).join(".zkp-used");
            let (j, n) = zkproto::copy::restore(&network(net)?, &zkproto::guard::key(&site_key(Path::new(d))?), std::slice::from_ref(&f))?[0];
            println!("{}: {n} entries, from the copy at guard {j}\nNow start the site with --guards. If the copy is incomplete the guards show it and one-time pages stay closed.", f.display());
        }
        ["get", u] => {
            let u = Url::parse(u).ok_or("damaged address; format: zkp://<64-digit key>@server:port/path")?;
            let card = wallet(&opt)?;
            let w: &dyn Wallet = card.as_ref().map_or(&NoWallet, |c| c);
            std::io::stdout().write_all(&get(&u, w).map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
        }
        ["ask", f, ref w @ ..] if !w.is_empty() => {
            let w = if ["age", "member"].contains(&w[0]) { w.to_vec() } else { [&["prove"], w].concat() };
            let r = rule(Path::new("."), &w)?;
            if r.once != Once::No { return Err("once and daily are only for pages; in a letter, a `mark` line already reveals two answers by the same person".into()); }
            let l = Lang::parse(&r.program)?;
            if let Some(n) = r.public.keys().find(|n| !l.publics.contains(n)) { return Err(format!("the program has no such public: {n}")); }
            let public = l.publics.iter().map(|n| r.public.get(n).copied().ok_or(format!("no value given for {n}"))).collect::<R<_>>()?;
            let (q, key) = letter::Request::new(opt.get("name").ok_or("--name is needed: whoever answers sees it")?, &r.program, public, opt.get("issuer").map(|p| list(&list_at(p))).transpose()?, opt.get("setup").map(|d| Setup::load(&l, Path::new(d.as_str()))).transpose()?.as_ref())?;
            create(Path::new(&format!("{f}.secret")), hex(&key).as_bytes(), 0o600)?;
            create(Path::new(f), &q.bytes(), 0o644)?;
            println!("request {}\nsend only the file {f}. Keep a copy of it and the file {f}.secret: you will check the answers with them", q.id());
            if l.marks == 0 { println!("WARNING: the program has no mark; two answers by the same person cannot be told apart"); }
        }
        ["reply", f, to] => {
            let q = letter::read(Path::new(f)).map_err(|e| format!("{f}: {e}"))?;
            let m = q.reply(&wallet(&opt)?.ok_or(format!("--key is needed to answer\n{}", q.describe()))?)?;
            create(Path::new(to), m.encode().as_bytes(), 0o600)?;
            println!("answer written: {to}");
        }
        ["verify", f, ref rs @ ..] if !rs.is_empty() => {
            let q = letter::read(Path::new(f)).map_err(|e| format!("{f}: {e}"))?;
            let key = ask_key(f)?;
            results(rs, q.check(&key, &letters(rs)?)?)?;
        }
        ["publish", f, r, to] => {
            let q = letter::read(Path::new(f)).map_err(|e| format!("{f}: {e}"))?;
            create(Path::new(to), q.publish(&ask_key(f)?, &letters(&[r])?[0])?.encode().as_bytes(), 0o644)?;
            println!("certificate written: {to}\ngive {f}, {to} and the setup folder to whoever will check it ({f}.secret stays with you)");
        }
        ["confirm", d, f, ref rs @ ..] if !rs.is_empty() => {
            let q = letter::read(Path::new(f)).map_err(|e| format!("{f}: {e}"))?;
            let s = Setup::load(&q.l, Path::new(d))?;
            let r = q.confirm(&s, &letters(rs)?)?;
            println!("request: {}\n{}", q.name, q.l.text.lines().map(|x| format!("  {x}\n")).chain(q.l.publics.iter().zip(&q.public).map(|(k, v)| format!("  ({k} = {v})\n"))).collect::<String>().trim_end());
            if let Some(l) = &q.list { println!("list: {} people, issuer {}\n  (check separately that this issuer is genuine)", l.alive(), hex(&l.issuer)); }
            println!("the key was made by: {}\n  (someone you trust should find their receipt with `zkp audit {d} RECEIPT`)", s.both().join(", "));
            results(rs, r)?;
        }
        ["forgive", u] => {
            let u = Url::parse(u).ok_or("damaged address; format: zkp://<64-digit key>@server:port/path")?;
            println!("{}", if wallet(&opt)?.ok_or("--key is needed")?.forgive(&u.site)? { "proofs may be given to the site again" } else { "there is no recorded ban for this site" });
        }
        ["browse", ref port @ ..] if port.len() < 2 => {
            let port: u16 = port.first().map_or(Ok(7070), |p| p.parse()).map_err(|_| "damaged port")?;
            let l = TcpListener::bind(("127.0.0.1", port)).map_err(|e| format!("127.0.0.1:{port}: {e}"))?;
            let port = l.local_addr().map_err(|e| e.to_string())?.port();
            let g = Arc::new(Gateway::new(wallet(&opt)?, port));
            println!("{}", g.home());
            g.serve(l);
        }
        _ => return Err(HELP.into()),
    }
    Ok(())
}
fn main() {
    let a: Vec<_> = std::env::args().skip(1).collect();
    if let Err(e) = go(&a) { eprintln!("{e}"); std::process::exit(1); }
}
