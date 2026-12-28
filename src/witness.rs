//! Silencing a relay whose log fell behind. A relay started from an old backup or a file missing its end has forgotten its latest votes and might vote a second time
//! for the same slot; it cannot tell by looking at its own file. Once a second each relay signs the number of its last record on disk and leaves it with the others (`MARK`).
//! A relay that sees a larger number with its own signature knows its log is behind and never answers a request again.
//!
//! - At startup a relay does not vote before hearing from `n-1-f` others. A malicious relay cannot silence anyone (the number carries its owner's signature); it can only hide what it knows.
//! - Losing votes given after the last number was left, roughly the last second before a crash, is not detected. Strict mode (`strict`) closes this:
//!   no answer is given before its number is on the disks of `n-1-f` others.
//! - It is also missed if all the honest relays were rolled back too, or never received that number.
use crate::{client::Net, copy::{self, Copies, Owner}, link::Link, node::Network, relay::{sync_dir, Relay}, wire::*};
use ed25519_dalek::{Signer, SigningKey};
use std::{collections::{HashMap, HashSet}, fs::{File, OpenOptions}, io::Write, path::{Path, PathBuf}, sync::{atomic::{AtomicBool, Ordering::SeqCst}, mpsc, Arc, Condvar, Mutex}, time::{Duration, Instant}};

pub const ASKING: &str = "503 ASKING_PEERS";
pub const BEHIND: &str = "409 LOG_BEHIND";
/// The number is left at this interval.
const EVERY: Duration = Duration::from_secs(1);
/// Even if unchanged, once every so many rounds: so that restarted relays learn it too.
const AGAIN: u64 = 30;
/// The number file is rewritten once it exceeds this size.
const MARKS: usize = 64 << 10;
pub const UNSEEN: &str = "503 NOT_WITNESSED";

/// The party whose number is tracked and who is silenced when behind
pub trait Voice: Send { /** number of the last record on disk */ fn tip(&self) -> u64; fn mute(&mut self, why: Option<&'static str>); }
impl Voice for Relay { fn tip(&self) -> u64 { Relay::tip(self) } fn mute(&mut self, why: Option<&'static str>) { self.mute = why; } }
#[derive(Clone, Copy, PartialEq)]
enum State { Asking, Ready, Behind }
#[derive(Default)]
struct Seen { by: HashMap<usize, (u64, String)>, /** those not yet on disk */ dirty: HashSet<usize> }
/// In strict mode: the awaited number and what each relay has written to disk
#[derive(Default)]
struct Kept { want: u64, by: HashMap<usize, u64> }
pub struct Witness { /** in strict mode, attaches new records to the number (`copy::Owner::push`) */ own: std::sync::OnceLock<Arc<Owner>>, net: Arc<Network>, i: usize, key: SigningKey, r: Arc<Mutex<dyn Voice>>, file: PathBuf, seen: Mutex<Seen>, st: Mutex<State>, cv: Condvar, heard: Mutex<HashSet<usize>>, busy: Mutex<HashSet<usize>>, /** number of the other log kept beside the relay */ also: Box<dyn Fn() -> u64 + Send + Sync>, disk: Mutex<Option<(File, usize)>>, tight: AtomicBool, kept: Mutex<Kept>, poke: Condvar }
/// Contains the network's identity: a number from another network using the same key is not valid here.
pub fn mark_stmt(net: &str, from: usize, count: u64) -> String { format!("zkp-v0|MARK|{net}|{from}|{count}") }
impl Witness {
    /// `also`: number of the relay's second log, if any (the ballot box). The number left is the sum of both; neither ever decreases, so one falling back is enough to notice.
    pub fn start(net: Arc<Network>, i: usize, key: SigningKey, r: Arc<Mutex<dyn Voice>>, log: &Path, also: impl Fn() -> u64 + Send + Sync + 'static) -> Result<Arc<Witness>, String> {
        let mut file = log.as_os_str().to_owned();
        file.push(".marks");
        let w = Arc::new(Witness { own: Default::default(), net, i, key, r, file: file.into(), seen: Mutex::default(), st: Mutex::new(State::Asking), cv: Condvar::new(), heard: Mutex::default(), busy: Mutex::default(), also: Box::new(also), disk: Mutex::default(), tight: AtomicBool::new(false), kept: Mutex::default(), poke: Condvar::new() });
        w.r.lock().unwrap().mute(Some(ASKING));
        // The side file is only an aid: unsigned lines are skipped, and what is missing is learned from the others. It also holds the relay's own last number.
        let (t, _) = whole(&w.file, "\n").map_err(|e| e.to_string())?;
        for l in t.lines() { if let [f, c, s] = l.split(' ').collect::<Vec<_>>()[..] { if let (Ok(f), Ok(c)) = (f.parse(), c.parse()) { w.note(f, c, s); } } }
        w.judge();
        let me = w.clone();
        std::thread::spawn(move || {
            let (mut turn, mut told) = (0, None);
            loop {
                let (tip, st) = (me.tip(), *me.st.lock().unwrap());
                if st != State::Ready || told != Some(tip) || turn % AGAIN == 0 { me.round(tip, st == State::Asking); told = Some(tip); }
                me.save();
                turn += 1;
                std::thread::sleep(if st == State::Asking { Duration::from_millis(100) } else { EVERY });
            }
        });
        Ok(w)
    }
    /// May the relay answer? At startup waits at most `most` for the others.
    pub fn wait(&self, most: Duration) -> bool {
        *self.cv.wait_timeout_while(self.st.lock().unwrap(), most, |s| *s == State::Asking).unwrap().0 == State::Ready
    }
    /// Only a number signed by `from` itself and larger than the known one is stored.
    fn note(&self, from: usize, count: u64, sig: &str) -> bool {
        if from >= self.net.p.n || self.seen.lock().unwrap().by.get(&from).is_some_and(|x| x.0 >= count) { return false; }
        if !self.net.p.sig_ok(from, &mark_stmt(&self.net.id, from, count), sig) { return false; }
        let mut s = self.seen.lock().unwrap();
        if s.by.get(&from).is_some_and(|x| x.0 >= count) { return false; }
        s.by.insert(from, (count, sig.to_ascii_lowercase()));
        s.dirty.insert(from);
        true
    }
    /// Takes another's number and returns the largest it knows for that relay. Tells only the number's owner (the request carries its signature):
    /// if it told everyone, someone asking once a second would learn when votes arrive.
    pub fn answer(&self, m: &Msg) -> Msg {
        let Ok(from) = crate::relay::num::<usize>(m, "from") else { return Msg::new("400 BAD from") };
        let (Ok(c), Ok(s)) = (crate::relay::num(m, "count"), m.get("sig")) else { return Msg::new("403 NOT_YOURS") };
        if from >= self.net.p.n || !self.net.p.sig_ok(from, &mark_stmt(&self.net.id, from, c), s) { return Msg::new("403 NOT_YOURS"); }
        self.note(from, c, s);
        if from == self.i { self.judge(); }
        let kept = m.get("keep").is_ok() && self.save(); // in strict mode, the asker does not wait for an answer until its number is on disk
        match self.seen.lock().unwrap().by.get(&from) { Some((c, s)) => { let a = Msg::new("200 OK").with("count", c.to_string()).with("sig", s); if kept { a.with("kept", "1") } else { a } } None => Msg::new("200 OK") }
    }
    /// If a number carrying our own signature is larger than what is on disk, the log is behind.
    fn judge(&self) {
        let Some(c) = self.seen.lock().unwrap().by.get(&self.i).map(|x| x.0) else { return };
        let mut r = self.r.lock().unwrap(); // the number is read after the relay's: every signed number was already on disk by then
        let tip = r.tip() + (self.also)();
        if c <= tip { return; }
        r.mute(Some(BEHIND));
        let mut s = self.st.lock().unwrap(); // same lock order as `round`; startup cannot finish in between and lift the silence
        if *s != State::Behind { eprintln!("LOG IS BEHIND: the file has {tip} records, but {c} records were signed before. An old backup or a file missing its end is in use. With this file no votes are given and no one-time entry is opened; restore the right log file and restart."); }
        *s = State::Behind;
        self.cv.notify_all();
    }
    fn round(self: &Arc<Self>, tip: u64, asking: bool) {
        let sig = self.sign(tip);
        self.note(self.i, tip, &sig);
        let m = Msg::new("MARK zkp://net/relay").with("from", self.i.to_string()).with("count", tip.to_string()).with("sig", sig);
        let (tx, rx) = mpsc::channel();
        for j in (0..self.net.p.n).filter(|j| *j != self.i) {
            if !self.busy.lock().unwrap().insert(j) { continue; } // a slow relay gets no second request
            let (me, m, tx) = (self.clone(), m.clone(), tx.clone());
            std::thread::spawn(move || {
                if let Some(a) = me.net.call(j, &m).filter(|a| a.head == "200 OK") {
                    if let (Ok(c), Ok(s)) = (crate::relay::num(&a, "count"), a.get("sig")) { if me.note(me.i, c, s) { me.judge(); } }
                    me.heard.lock().unwrap().insert(j);
                }
                me.busy.lock().unwrap().remove(&j);
                let _ = tx.send(());
            });
        }
        drop(tx);
        if !asking { return; }
        // Once enough answers arrived, slow ones are waited for at most two more seconds; a later answer is still used.
        let (t, need) = (Instant::now(), self.net.p.n - 1 - self.net.p.f);
        let enough = || self.heard.lock().unwrap().len() >= need;
        loop {
            match rx.recv_timeout(Duration::from_millis(50)) { Err(mpsc::RecvTimeoutError::Disconnected) => break, _ => if t.elapsed() > Duration::from_secs(2) { break } }
        }
        if !enough() { return; }
        let mut r = self.r.lock().unwrap();
        let mut s = self.st.lock().unwrap();
        if *s == State::Asking { *s = State::Ready; r.mute(None); self.cv.notify_all(); }
    }
    /// Writes new numbers to disk. Appends, and rewrites when the file grows; simultaneous arrivals share one write.
    fn save(&self) -> bool {
        let mut d = self.disk.lock().unwrap();
        let (new, all) = {
            let mut s = self.seen.lock().unwrap();
            if s.dirty.is_empty() { return true; }
            let line = |f: &usize| { let (c, g) = &s.by[f]; format!("{f} {c} {g}\n") };
            let t: String = s.dirty.iter().map(line).collect();
            let whole = d.as_ref().map_or(true, |x| x.1 + t.len() > MARKS).then(|| s.by.keys().map(line).collect::<String>());
            (t, (whole, std::mem::take(&mut s.dirty)))
        };
        let mut go = || -> std::io::Result<()> {
            if let Some(t) = &all.0 {
                *d = None;
                let mut tmp = self.file.clone().into_os_string();
                tmp.push(".tmp");
                let mut f = File::create(&tmp)?;
                f.write_all(t.as_bytes())?;
                f.sync_all()?;
                std::fs::rename(&tmp, &self.file)?;
                sync_dir(&self.file)?;
                *d = Some((OpenOptions::new().append(true).open(&self.file)?, t.len()));
            } else if let Some((f, n)) = d.as_mut() {
                f.write_all(new.as_bytes())?;
                f.sync_data()?;
                *n += new.len();
            }
            Ok(())
        };
        if let Err(e) = go() {
            eprintln!("{}: {e}", self.file.display());
            *d = None; // its end is uncertain: rewritten next time
            self.seen.lock().unwrap().dirty.extend(all.1);
            return false;
        }
        true
    }
    fn tip(&self) -> u64 { self.r.lock().unwrap().tip() + (self.also)() }
    /// Strict mode: keeps one connection open to each of the `n-1-f` other relays; `hold` delays the answer until the number is on their disk.
    pub fn strict(self: &Arc<Self>) {
        if self.tight.swap(true, SeqCst) { return; }
        for j in (0..self.net.p.n).filter(|j| *j != self.i) {
            let me = self.clone();
            std::thread::spawn(move || {
                let (mut link, mut slow) = (None, 50);
                loop {
                    drop(me.poke.wait_while(me.kept.lock().unwrap(), |k| k.by.get(&j).is_some_and(|c| *c >= k.want)).unwrap());
                    let tip = me.tip();
                    let m = Msg::new("MARK zkp://net/relay").with("from", me.i.to_string()).with("count", tip.to_string()).with("sig", me.sign(tip)).with("keep", "1");
                    let m = match me.own.get() { Some(o) => o.push(&me.net.id, j, tip, m), None => m };
                    let ask = |mut l: Link| { l.say(&m).ok()?; let a = l.hear().ok()?; Some((l, a)) };
                    let a = link.take().and_then(ask).or_else(|| ask(me.net.link(j).ok()?)); // an idle connection may have been closed
                    let kept = a.as_ref().and_then(|(_, a)| if a.head == "200 OK" && a.get("kept").is_ok() { crate::relay::num::<u64>(a, "count").ok() } else { None });
                    match (a, kept) {
                        (Some((l, a)), Some(c)) if c >= tip => {
                            (link, slow) = (Some(l), 50);
                            if c > tip { if let Ok(s) = a.get("sig") { if me.note(me.i, c, s) { me.judge(); } } }
                            let mut k = me.kept.lock().unwrap();
                            k.by.insert(j, tip); // the number we sent, not the one in the answer
                            me.poke.notify_all();
                        }
                        _ => { std::thread::sleep(Duration::from_millis(slow)); slow = (slow * 2).min(1000); } // relay down or old
                    }
                }
            });
        }
    }
    /// Is every record on disk so far also visible on the disks of `n-1-f` others? Does not wait if strict mode is off.
    /// Startup also waits for `n-1-f` answers: two such sets share at least `n-1-2f` members (`tools/witness.py`).
    pub fn hold(&self, most: Duration) -> bool {
        if !self.tight.load(SeqCst) { return true; }
        let (tip, need) = (self.tip(), self.net.p.n - 1 - self.net.p.f);
        let mut k = self.kept.lock().unwrap();
        if tip > k.want { k.want = tip; self.poke.notify_all(); }
        let (_k, t) = self.poke.wait_timeout_while(k, most, |k| k.by.values().filter(|c| **c >= tip).count() < need).unwrap();
        !t.timed_out()
    }
    fn sign(&self, tip: u64) -> String { hex(&self.key.sign(mark_stmt(&self.net.id, self.i, tip).as_bytes()).to_bytes()) }
}
/// Requests relays send each other: number (`MARK`), log piece (`LOG`), stored copy (`COPY`)
pub(crate) struct Desk { pub eye: Arc<Witness>, pub own: Arc<Owner>, pub copies: Option<Arc<Copies>>, pub log: PathBuf }
impl Desk {
    /// `files`: the relay's log files; `keep`: also keep copies of the others
    pub fn new(eye: Arc<Witness>, log: &Path, files: Vec<PathBuf>, keep: bool) -> Desk {
        let copies = keep.then(|| Copies::start(eye.net.clone(), eye.i, eye.key.clone(), log, files.len()));
        Desk::with(eye, log, files, copies)
    }
    pub fn with(eye: Arc<Witness>, log: &Path, files: Vec<PathBuf>, copies: Option<Arc<Copies>>) -> Desk { { let own = Arc::new(Owner::new(&eye.net.id, &eye.key, files)); let _ = eye.own.set(own.clone()); Desk { own, copies, log: log.into(), eye } } }
    fn answer(&self, m: &Msg) -> Option<Msg> {
        let (net, i) = (&self.eye.net, self.eye.i);
        Some(match m.head.split(' ').next()? {
            "MARK" => {
                // the copy and the number reach the disk together
                if let (Some(c), Ok(f)) = (&self.copies, crate::relay::num(m, "from")) { c.take(net, i, f, m); }
                let mut a = self.eye.answer(m);
                // a relay keeping copies acknowledges a number only once its copy contains it
                if let (true, Some(c)) = (a.get("kept").is_ok(), &self.copies) {
                    if !crate::relay::num(m, "from").and_then(|f| Ok(c.until(f, crate::relay::num(m, "count")?, Duration::from_secs(4)))).unwrap_or(false) { a = Msg::new("503 NOT_COPIED"); }
                }
                a
            }
            // A relay whose log may be behind does not hand it out: it could replace the good copy at the others.
            "LOG" if !self.eye.wait(Duration::ZERO) => Msg::new(ASKING),
            "LOG" => self.own.answer(net, i, m, self.eye.tip()).unwrap_or_else(|e| Msg::new(&e)),
            "COPY" => copy::give(net, i, &self.log, m).unwrap_or_else(|e| Msg::new(&e)),
            _ => return None,
        })
    }
    /// False if it is not a relay request. Connections between relays stay open: no new handshake per request.
    pub fn serve(&self, c: &mut Link, m: &Msg, pass: &crate::door::Pass) -> bool {
        use crate::door::State;
        let Some(mut a) = self.answer(m) else { return false };
        loop {
            pass.state(State::Idle);
            if c.say(&a).is_err() || !a.head.starts_with("200") { return true; }
            let Ok(m) = c.hear() else { return true };
            pass.state(State::Working);
            a = match self.answer(&m) { Some(a) => a, None => return true };
        }
    }
}
