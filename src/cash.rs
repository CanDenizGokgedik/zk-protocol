//! Payment network: payment relays running as separate processes, and a wallet on disk (`zkp cash ..`).
//!
//! **Test money only.** The setup of the payment circuits has a fixed seed: anyone who sees the code can mint money with forged proofs. Nobody checks the initial balances either.
//! Network file: `zkp-cash-v2 f q start-day`, one `identity@server:port` (`attest::card`) per line, then `account account=commitment` lines.
//! There is no shared list: `f+1` relays sign a new leaf jointly, the wallet keeps the signature and uses it inside the proof (v0.90).
use crate::{attest::{self, Ring, Seals}, client::*, door::{Door, Limits, State}, link::Link, node::{via, Hidden, Network, Warm}, relay::*, wire::*, witness::{self, Desk, Witness}, copy::{files, PATIENCE}, zk};
use ark_bn254::Fr;
use chacha20poly1305::{aead::{Aead, KeyInit, Payload}, XChaCha20Poly1305};
use ed25519_dalek::SigningKey;
use sha2::{Digest, Sha256};
use std::{fs, io::Write, net::TcpListener, os::unix::fs::OpenOptionsExt, path::{Path, PathBuf}, sync::{Arc, Mutex}, time::Duration};
type R<T> = Result<T, String>;

#[derive(Clone)]
pub struct Cash { pub net: Network }
impl Cash {
    pub fn text(f: usize, start: u64, relays: &[String], accounts: &[String]) -> R<String> {
        let t = format!("zkp-cash-v2 {f} {} {start}\n{}\n{}", 2 * f + 1, relays.join("\n"), accounts.iter().map(|a| format!("account {a}\n")).collect::<String>());
        Self::parse(&t).map(|_| t)
    }
    pub fn parse(t: &str) -> R<Cash> {
        let (h, rest) = t.split_once('\n').ok_or("network file is empty")?;
        if h.starts_with("zkp-cash-v1 ") { return Err("this network file is from an old version (with a shared list); set up the network again".into()); }
        let ["zkp-cash-v2", f, q, start] = h.split(' ').collect::<Vec<_>>()[..] else { return Err("not a payment network file".into()) };
        let (acc, relays): (Vec<_>, Vec<_>) = rest.lines().partition(|l| l.starts_with("account "));
        if relays.iter().any(|l| l.starts_with("opener ")) { return Err("a payment network has no openers".into()); }
        let (mut plain, mut ring) = (vec![], vec![]);
        for l in relays {
            let (k, at) = l.split_once('@').ok_or(format!("damaged relay line: {l}"))?;
            let (id, a) = attest::uncard(k).ok_or(format!("damaged relay identity (made by `zkp cash key`): {l}"))?;
            plain.push(format!("{id}@{at}"));
            ring.push(a);
        }
        let mut net = Network::parse(&format!("zkp-net-v1 {f} {q} {start}\n{}\n", plain.join("\n")))?;
        net.p.seals = Some(Arc::new(Seals::only(Ring::new(ring, net.p.f + 1).ok_or("the relays' signing keys repeat")?)));
        for a in acc {
            let (k, c) = a["account ".len()..].split_once('=').filter(|(k, c)| unfr(k).is_some() && unfr(c).is_some()).ok_or(format!("damaged account line: {a}"))?;
            if net.p.genesis.insert(k.into(), c.into()).is_some() { return Err(format!("duplicate account: {k}")); }
        }
        net.id = hex(&Sha256::digest(t));
        Ok(Cash { net })
    }
    /// The shared zone everyone uses: the first `3f+1` relays. A personal choice of zone would give the spender away.
    pub fn zone(&self) -> u64 { mask(&(0..3 * self.net.p.f + 1).collect::<Vec<_>>()) }
    /// Possible entries: those outside the zone. An entry inside the zone would tell, from its own approval missing in the certificate, that the payment came from its own
    /// client; one outside is never asked anyway. If `n = 3f+1` there is nobody outside and this leak remains.
    pub fn entries(&self) -> u64 { let out = self.net.p.all() & !self.zone(); if out == 0 { self.net.p.all() } else { out } }
    /// The way to the relays. Unless direct, all go through a single entry: the entry sees the network address but not the request, and is not asked itself.
    fn way(&self, sk: Fr, direct: bool) -> R<Warm<'_>> {
        if direct { return Ok(Warm::new(self.net.p.n, |i| self.net.link(i))); }
        let h = Hidden::among(&self.net, sk, self.entries())?;
        Ok(Warm::new(self.net.p.n, move |i| h.path(i)))
    }
}
/// Keys of all circuits; built at the start so the first request does not wait.
fn keys() { std::thread::scope(|s| for k in [attest::k_spend_sealed, attest::k_pass_sealed, attest::k_burn_sealed, attest::k_roll_batch_sealed, attest::k_roll_slots_sealed, attest::k_claim_sealed, zk::k_split] { s.spawn(move || { k(); }); }) }
/// Payment relay. If `log` is deleted the relay forgets which rights were spent; if the other relays show this it stays silent (`witness.rs`).
pub fn relay(cash: Cash, key: SigningKey, log: &Path, l: TcpListener) -> R<()> { relay_with(cash, key, log, l, Limits::default()) }
pub fn relay_with(cash: Cash, key: SigningKey, log: &Path, l: TcpListener, lim: Limits) -> R<()> {
    let i = cash.net.p.keys.iter().position(|k| *k == key.verifying_key()).ok_or("this key is not in the network file")?;
    if cash.net.p.seals.as_ref().map(|s| s.ring.keys[i]) != Some(attest::Key::of(&key).a) { return Err("the signing key in the network file is not this relay's".into()); }
    keys();
    let r = Arc::new(Mutex::new(Relay::open(i, key.clone(), cash.net.p.clone(), log).map_err(|e| e.to_string())?));
    let eye = Witness::start(Arc::new(cash.net.clone()), i, key.clone(), r.clone(), log, || 0)?;
    if lim.strict { eye.strict(); }
    let desk = Arc::new(Desk::new(eye.clone(), log, files(log, false), lim.copies));
    let (clock, cal, ready, own) = (r.clone(), cash.clone(), eye.clone(), desk.clone());
    std::thread::spawn(move || loop {
        if !ready.wait(Duration::from_secs(1)) { std::thread::sleep(Duration::from_secs(1)); continue; } // a silenced relay does not write to its log
        let (was, week) = (clock.lock().unwrap().epoch(), cal.net.week());
        if week > was && week < zk::EPOCHS { clock.lock().unwrap().advance(week); if let Err(e) = Relay::tidy_with(&clock, |p| own.own.prepare(0, p, PATIENCE)) { eprintln!("could not compact the log: {e}"); } }
        std::thread::sleep(Duration::from_secs(1));
    });
    let door = Door::new(lim);
    let (net, key) = (Arc::new(cash.net), Arc::new(key));
    for s in l.incoming() {
        let Ok(s) = s else { door.relieve(); std::thread::sleep(Duration::from_millis(10)); continue };
        let Some(pass) = door.enter(s) else { continue };
        let (r, net, key, eye, desk) = (r.clone(), net.clone(), key.clone(), eye.clone(), desk.clone());
        std::thread::spawn(move || {
            let Ok(mut c) = Link::accept(Box::new(pass.s.clone()), &net.id, &key) else { return };
            let Ok(m) = c.hear() else { return };
            if via(&net, i, &pass, &mut c, &m) { return; }
            pass.state(State::Working);
            if desk.serve(&mut c, &m, &pass) { return; }
            eye.wait(Duration::from_secs(10));
            let mut a = Relay::serve(&r, &m);
            if a.head.starts_with("200") && !eye.hold(Duration::from_secs(5)) { a = Msg::new(witness::UNSEEN); }
            pass.state(State::Idle);
            let _ = c.say(&a);
        });
    }
    Ok(())
}

/// The most sources one payment can combine
pub const PARTS: usize = 8;
/// A wallet on disk. Locked while open: if two processes took two different steps on one account, the account would lock up.
pub struct Purse { pub c: Client, /** connect without an entry: every relay sees the network address together with the request */ pub direct: bool, at: PathBuf, net: String, key: Option<Arc<Key>>, _lock: fs::File }
/// File key derived from the password. Derivation is slow on purpose; it runs once on opening, and every write uses a fresh random nonce.
struct Key { salt: [u8; 16], c: XChaCha20Poly1305 }
impl Key {
    fn new(pass: &str) -> R<Key> { Self::with(pass, rand::random()) }
    /// Argon2id: 64 MB, 3 passes. The values belong to the version (`v4`) and are not read from the file: a modified file cannot weaken them or fill the memory.
    fn with(pass: &str, salt: [u8; 16]) -> R<Key> {
        if pass.is_empty() { return Err("the password cannot be empty".into()); }
        let mut k = [0; 32];
        let p = argon2::Params::new(64 << 10, 3, 1, Some(32)).map_err(|e| e.to_string())?;
        argon2::Argon2::new(argon2::Algorithm::Argon2id, argon2::Version::V0x13, p).hash_password_into(pass.as_bytes(), &salt, &mut k).map_err(|e| e.to_string())?;
        Ok(Key { salt, c: XChaCha20Poly1305::new(&k.into()) })
    }
}
/// Returns network, wallet and file key. A password given for an unencrypted file is refused: a file believed encrypted may have been swapped.
fn load(at: &Path, pass: Option<&str>) -> R<(String, Client, Option<Key>)> {
    let t = fs::read_to_string(at).map_err(|e| format!("{}: {e}", at.display()))?;
    let broken = || format!("{}: damaged wallet file", at.display());
    let (h, b) = t.split_once('\n').ok_or_else(broken)?;
    let b = unhex(b.trim_end()).ok_or_else(broken)?;
    let w: Vec<_> = h.split(' ').collect();
    if ["zkp-wallet-v1", "zkp-wallet-v2"].contains(&w[0]) { return Err(format!("{}: this wallet is from an old version; make a new wallet for the new network", at.display())); }
    let (net, b, key) = match (&w[..], pass) {
        (["zkp-wallet-v3", ..], Some(_)) => return Err(format!("{}: this wallet is not encrypted, but a password was given", at.display())),
        (["zkp-wallet-v3", net, sum], None) => { if hex(&Sha256::digest([net.as_bytes(), &b].concat())) != *sum { return Err(broken()); } (net, b, None) }
        (["zkp-wallet-v4", ..], None) => return Err(format!("{}: the wallet is encrypted, a password is needed", at.display())),
        (["zkp-wallet-v4", net, salt], Some(p)) if b.len() > 24 => {
            let k = Key::with(p, unhex(salt).and_then(|s| s.try_into().ok()).ok_or_else(broken)?)?;
            let b = k.c.decrypt(b[..24].into(), Payload { msg: &b[24..], aad: h.as_bytes() }).map_err(|_| format!("{}: wrong password or damaged file", at.display()))?;
            (net, b, Some(k))
        }
        _ => return Err(broken()),
    };
    Ok((net.to_string(), Client::from_bytes(&b).ok_or_else(broken)?, key))
}
/// Is the file encrypted? Checked before asking for a password.
pub fn sealed(at: &Path) -> R<bool> { Ok(fs::read(at).map_err(|e| format!("{}: {e}", at.display()))?.starts_with(b"zkp-wallet-v4 ")) }
/// A half-written file is never visible: the temporary file reaches the disk, then takes over.
fn write(at: &Path, net: &str, c: &Client, key: Option<&Key>) -> std::io::Result<()> {
    let b = c.bytes();
    let text = match key {
        None => format!("zkp-wallet-v3 {net} {}\n{}\n", hex(&Sha256::digest([net.as_bytes(), &b].concat())), hex(&b)),
        Some(k) => {
            let (h, n) = (format!("zkp-wallet-v4 {net} {}", hex(&k.salt)), rand::random::<[u8; 24]>());
            let x = k.c.encrypt(&n.into(), Payload { msg: &b, aad: h.as_bytes() }).map_err(|_| std::io::Error::other("could not encrypt"))?;
            format!("{h}\n{}{}\n", hex(&n), hex(&x))
        }
    };
    let tmp = PathBuf::from(format!("{}.tmp", at.display()));
    let mut f = fs::OpenOptions::new().write(true).create(true).truncate(true).mode(0o600).open(&tmp)?;
    f.write_all(text.as_bytes())?;
    f.sync_all()?;
    fs::rename(&tmp, at)?;
    let dir = at.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
    fs::File::open(dir)?.sync_all()
}
fn lock(at: &Path) -> R<fs::File> {
    let f = fs::OpenOptions::new().write(true).create(true).truncate(false).mode(0o600).open(format!("{}.lock", at.display())).map_err(|e| format!("{}: {e}", at.display()))?;
    f.try_lock().map_err(|_| format!("{}: the wallet is open in another command", at.display()))?;
    Ok(f)
}
impl Purse {
    /// New wallet. If `fund` > 0 also returns the `account=commitment` for the network file.
    pub fn create(at: &Path, fund: u64) -> R<Option<String>> { Self::create_with(at, fund, None) }
    /// With `pass`, the file is encrypted from the start.
    pub fn create_with(at: &Path, fund: u64, pass: Option<&str>) -> R<Option<String>> {
        let _l = lock(at)?;
        if at.exists() { return Err(format!("{}: already exists", at.display())); }
        let mut c = if fund > 0 { Client::new(fund) } else { Client::join() };
        c.geo = true;
        write(at, "-", &c, pass.map(Key::new).transpose()?.as_ref()).map_err(|e| format!("{}: {e}", at.display()))?;
        Ok((fund > 0).then(|| format!("{}={}", c.acct(), c.commitment())))
    }
    /// Reading without lock or password
    pub fn read(at: &Path) -> R<(String, Client)> { load(at, None).map(|x| (x.0, x.1)) }
    /// Rewrites the file with a new password; `None` removes the encryption. Old copies still open with the old password.
    pub fn repass(at: &Path, old: Option<&str>, new: Option<&str>) -> R<()> {
        let _l = lock(at)?;
        let (net, c, _) = load(at, old)?;
        write(at, &net, &c, new.map(Key::new).transpose()?.as_ref()).map_err(|e| format!("{}: {e}", at.display()))
    }
    /// The wallet is tied to the first network it is used on.
    pub fn open(at: &Path, cash: &Cash) -> R<Purse> { Self::open_with(at, cash, None) }
    pub fn open_with(at: &Path, cash: &Cash, pass: Option<&str>) -> R<Purse> {
        let l = lock(at)?;
        let (net, mut c, key) = load(at, pass)?;
        let key = key.map(Arc::new);
        if net != "-" && net != cash.net.id { return Err("this wallet belongs to another network".into()); }
        if !c.fresh && net == "-" && cash.net.p.genesis.get(&c.acct()) != Some(&c.commitment()) { return Err("this wallet's account is not in the network file".into()); }
        let (at, id) = (at.to_path_buf(), cash.net.id.clone());
        let (a, i, k) = (at.clone(), id.clone(), key.clone());
        c.journal = Some(Arc::new(move |c| write(&a, &i, c, k.as_deref()).map_err(|e| eprintln!("could not write the wallet: {e}")).is_ok()));
        Ok(Purse { c, direct: false, at, net: id, key, _lock: l })
    }
    pub fn save(&self) -> R<()> { write(&self.at, &self.net, &self.c, self.key.as_deref()).map_err(|e| format!("{}: {e}", self.at.display())) }
    /// Learns the epoch, finishes an incomplete account step, fetches missing signatures. If a signature is unavailable the command does not stop: the next operation reports its own error if it matters.
    pub fn sync(&mut self, cash: &Cash) -> R<()> {
        let (way, p) = (cash.way(self.c.sk, self.direct)?, &cash.net.p);
        self.c.sync(&way, p).map_err(why)?;
        self.c.resume(&way, p).map_err(why)?;
        let _ = self.c.seal_up(&way, p);
        self.save()
    }
    /// Sets collateral aside: eight rights of 1, 2, 4 .. 128 units. Returns the amount locked.
    pub fn lock(&mut self, cash: &Cash, unit: u64) -> R<u64> {
        if self.c.fresh { return Err("you have no account yet: add an incoming payment to it with `collect`".into()); }
        if !(1..=1 << 32).contains(&unit) { return Err("the unit must be between 1 and 2^32".into()); }
        let (way, p) = (cash.way(self.c.sk, self.direct)?, &cash.net.p);
        self.c.unit = unit;
        self.c.reserve(&way, p, cash.zone()).map_err(why)?;
        self.save()?;
        Ok(255 * unit)
    }
    /// A new payment request; for one use.
    pub fn bill(&mut self, cash: &Cash) -> R<String> {
        let b = self.c.invoice_in(&cash.net.p, cash.zone()).map_err(why)?;
        self.save()?; // if lost, the incoming payment cannot be received
        Ok(b)
    }
    /// Sources of a payment: the smallest single source that suffices; otherwise several (at most `PARTS`), largest first. Rights first, then received money.
    /// A source set aside for another unfinished payment is not chosen. Returns (source, amount).
    fn plan(c: &Client, amount: u64) -> Option<Vec<(String, u64)>> {
        let taken: Vec<&str> = c.bills.values().flat_map(|b| b.1.split(';')).map(|x| x.split('=').next().unwrap()).collect();
        let slots = c.resv.iter().enumerate().filter(|x| !x.1.done).flat_map(|(r, v)| (0..zk::SLOTS).filter(|i| !v.slots[*i].used).map(move |i| (format!("{r} {i}"), zk::weight(v.w, i))));
        let notes = c.inbox.iter().filter(|x| c.zoned.contains_key(&fr(x.0.rho))).map(|x| (fr(x.1), x.0.a));
        let (slots, notes): (Vec<_>, Vec<_>) = (slots.filter(|x| !taken.contains(&&x.0[..])).collect(), notes.filter(|x| !taken.contains(&&x.0[..])).collect());
        for v in [&slots, &notes] { if let Some(x) = v.iter().filter(|x| x.1 >= amount).min_by_key(|x| x.1) { return Some(vec![(x.0.clone(), amount)]); } }
        for mut v in [slots.clone(), notes.clone(), [slots, notes].concat()] {
            v.sort_by_key(|x| std::cmp::Reverse(x.1));
            let (mut left, mut out) = (amount, vec![]);
            for (s, w) in v.into_iter().take(PARTS) { let a = left.min(w); left -= a; out.push((s, a)); if left == 0 { return Some(out); } }
        }
        None
    }
    /// Pays `bill`; returns the certificates to hand to the receiver privately (one per part). If interrupted, repeat with the same request and amount; it continues from the same sources.
    /// Received money waits up to a day; `hurry` does not wait. If even one part must wait, none is sent.
    pub fn pay(&mut self, cash: &Cash, bill: &str, amount: u64, hurry: bool) -> R<Vec<Msg>> {
        if unfr(bill).is_none() || amount == 0 { return Err("damaged payment request or amount".into()); }
        let direct = self.direct;
        let c = &mut self.c;
        if c.invoices.contains_key(bill) { return Err("this request is yours; no need to pay yourself".into()); }
        let parts = match c.bills.get(bill) {
            Some((a, _)) if *a != amount => return Err(format!("a payment of {a} units was started for this request; it can only be repeated with the same amount")),
            Some((_, s)) => s.split(';').map(|x| x.split_once('=').and_then(|(s, a)| Some((s.to_string(), a.parse().ok()?)))).collect::<Option<Vec<(String, u64)>>>().ok_or("damaged wallet")?,
            None => Self::plan(c, amount).ok_or(format!("no right or received payment covers this amount (at most {PARTS} parts are combined); set collateral aside with `lock`"))?,
        };
        enum From { Slot(usize, usize), Note(Fr) }
        let from = parts.iter().map(|(s, a)| Some((match s.split_once(' ') { Some((r, i)) => From::Slot(r.parse().ok().filter(|r| *r < c.resv.len())?, i.parse().ok().filter(|i| *i < zk::SLOTS)?), None => From::Note(unfr(s)?) }, *a))).collect::<Option<Vec<_>>>().ok_or("damaged wallet")?;
        let sent = |c: &Client, x: &From| match x { From::Slot(r, i) => c.resv[*r].slots[*i].event.is_some(), From::Note(l) => c.passes.get(&fr(*l)).map_or(false, |x| x.event.is_some()) };
        let (way, p) = (cash.way(c.sk, direct)?, &cash.net.p);
        let to: Vec<_> = (0..p.n).filter(|i| cash.zone() >> i & 1 == 1).collect();
        for (x, _) in &from {
            if sent(c, x) { continue; }
            let leaf = match x { From::Slot(r, _) => c.resv[*r].r, From::Note(l) => *l };
            // if even one part is unsigned, none is sent
            if !c.seals.contains_key(&fr(leaf)) { return Err(why(Fail(vec![Msg::new("404 NOT_SEALED")]))); }
            if hurry { c.hurry(leaf); }
            let left = match x { From::Slot(r, _) => c.rests(*r), From::Note(l) => c.waits(*l) };
            if !left.is_zero() { return Err(why(Fail(vec![Msg::new(&format!("425 PAUSE {}", left.as_secs() + 1))]))); }
        }
        // all parts are recorded before the first is sent: a retry does not choose another source
        c.bills.insert(bill.into(), (amount, parts.iter().map(|(s, a)| format!("{s}={a}")).collect::<Vec<_>>().join(";")));
        let mut out = Ok(vec![]);
        for (x, a) in &from {
            // connections open while the proof is computed
            let m = std::thread::scope(|s| {
                s.spawn(|| way.warm(&to));
                match x { From::Slot(r, i) => c.pay(&way, p, *r, *i, bill, *a, &[], &mut || ()), From::Note(l) => c.pass(&way, p, *l, bill, *a, &[], &mut || ()) }
            });
            match (m, &mut out) { (Ok(m), Ok(v)) => v.push(m), (Err(e), _) => { out = Err(why(e)); break; } _ => unreachable!() }
        }
        // if no part was sent, the request can be paid from another source
        if !from.iter().any(|(x, _)| sent(c, x)) { c.bills.remove(bill); }
        self.save()?;
        out
    }
    /// Is there a source set aside by an unfinished payment but not yet sent? If collecting or releasing used it up, the payment could never finish.
    fn whole(&self) -> R<()> {
        let c = &self.c;
        let waits = |s: &str| match s.split_once(' ').map(|(r, i)| (r.parse::<usize>(), i.parse::<usize>())) {
            Some((Ok(r), Ok(i))) => c.resv.get(r).map_or(false, |v| !v.done && v.slots.get(i).map_or(false, |s| s.event.is_none())),
            _ => c.passes.get(s).map_or(true, |x| x.event.is_none()),
        };
        match c.bills.iter().find(|b| b.1 .1.split(';').any(|x| waits(x.split('=').next().unwrap()))) { Some((b, (a, _))) => Err(format!("a payment is unfinished, complete it first: request {b}, amount {a}")), None => Ok(()) }
    }
    /// Checks incoming certificates; a payment may have several parts. If Ok, all are final. A part received before is not counted again. Returns the newly received amount.
    pub fn take(&mut self, cash: &Cash, slips: &[Msg]) -> R<u64> {
        let way = cash.way(self.c.sk, self.direct)?;
        let (mut got, mut old, mut bad) = (0, 0, None);
        for m in slips { match self.c.accept(&way, &cash.net.p, m) { Ok(a) => got += a, Err(e) if e.0.iter().any(|m| m.head == "409 ALREADY_ACCEPTED") => old += 1, Err(e) => bad = Some(why(e)) } }
        self.save()?;
        if let Some(e) = bad { return Err(if got > 0 { format!("{e}\nfrom the other parts of the certificate {got} units were received; NOT ALL OF IT") } else { e }); }
        if got == 0 && old > 0 { return Err("this certificate was already received".into()); }
        if got == 0 { return Err("empty certificate".into()); }
        Ok(got)
    }
    /// Adds received payments to the account (at most eight at a time); opens the account if there is none (its fee is burned). Returns the amount added.
    pub fn collect(&mut self, cash: &Cash) -> R<u64> {
        self.whole()?;
        let (way, p, c) = (cash.way(self.c.sk, self.direct)?, &cash.net.p, &mut self.c);
        if c.inbox.is_empty() { return Err("no payment to collect".into()); }
        if !c.inbox.iter().any(|x| c.seals.contains_key(&fr(x.1))) { return Err(why(Fail(vec![Msg::new("404 NOT_SEALED")]))); }
        let got = c.claim(&way, p, &[]).map_err(why)?;
        self.save()?;
        Ok(got)
    }
    /// Releases the collateral: burns unused rights and adds the refund to the account. Repeat if interrupted. Returns the refund.
    pub fn free(&mut self, cash: &Cash) -> R<u64> {
        self.whole()?;
        let (way, p) = (cash.way(self.c.sk, self.direct)?, &cash.net.p);
        let mut back = 0;
        for ri in 0..self.c.resv.len() {
            if self.c.resv[ri].done { continue; }
            let c = &mut self.c;
            if c.resv[ri].batch.is_none() && c.close(&way, p, ri, &[]).is_empty() { return Err("could not burn the rights: relays unreachable; try again later".into()); }
            self.save()?;
            back += self.c.settle(&way, p, ri, &[], &[]).map_err(why)?;
            self.save()?;
        }
        Ok(back)
    }
    pub fn show(&self) -> String {
        let c = &self.c;
        let mut t = if c.fresh { "account: none yet\n".to_string() } else { format!("account balance: {}\n", c.b) };
        for v in c.resv.iter().filter(|v| !v.done) {
            let left: Vec<_> = (0..zk::SLOTS).filter(|i| !v.slots[*i].used).map(|i| zk::weight(v.w, i).to_string()).collect();
            t += &format!("collateral: rights left {}; it burns in {} weeks, release it before that with `free`\n", if left.is_empty() { "none".into() } else { left.join(" ") }, (zk::born(v.w) + zk::LIFE).saturating_sub(c.epoch));
        }
        if !c.inbox.is_empty() { t += &format!("received, not collected: {}\n", c.inbox.iter().map(|x| x.0.a.to_string()).collect::<Vec<_>>().join(" ")); }
        if c.pending.is_some() { t += "an account step is unfinished; the next command completes it\n"; }
        t
    }
}
/// Shared text for too few relays
pub const FEW: &str = "not enough relays answer";
fn why(e: Fail) -> String {
    let mut h: Vec<_> = e.0.iter().map(|m| m.head.clone()).collect();
    h.sort();
    h.dedup();
    let has = |x: &str| h.iter().find(|m| m.starts_with(x));
    if let Some(m) = has("425 PAUSE ") { return format!("this money is new; it should wait {} more seconds so timing cannot trace it (--hurry does not wait)", &m[10..]); }
    if let Some(m) = has("429 WAIT") { return format!("the account took steps too often; try again later ({m})"); }
    for (k, t) in [("404 NOT_SEALED", "the relays have not signed this money yet; try again shortly"), ("402 LOW_BALANCE", "the balance does not cover this collateral; try a smaller --unit"), ("402 TOO_FEW", "incoming payments do not cover the account opening fee (4 units)"), ("404 NOT_MY_INVOICE", "this certificate does not belong to one of your requests"),
        ("409 ALREADY_ACCEPTED", "this certificate was already received"), ("403 WRONG_AMOUNT", "the amount in the certificate is not right"), ("410 EXPIRED", "the collateral has expired"), ("500 NOT_SAVED", "the wallet could not be written to disk; nothing was sent"), ("504", FEW)] { if has(k).is_some() { return t.into(); } }
    if h.is_empty() { format!("{FEW}; repeat the same command") } else { format!("failed: {}", h.join(", ")) }
}
