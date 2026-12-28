//! Guards for a site's one-time entry log. A site that lost its log or started from an old backup would forget who already entered and let them in twice.
//!
//! The guard list is a network file as in `node.rs`; the first line is the site, the others are guards. The mechanism of the relay log (`witness.rs`, strict mode; `copy.rs`) is used as is:
//! - A one-time page is not served until its entry record is, encrypted, on the disks of `n-1-f` guards.
//! - At startup the site asks `n-1-f` guards for its last number; if its file is behind, one-time pages stay closed. Other pages are unaffected.
//! - A guard sees how many entries there are and when; it does not see who entered, which page, or the answers (records are padded to one size).
use crate::{copy::Copies, door::{Door, Limits}, link::Link, node::Network, wire::*, witness::{Desk, Voice, Witness}};
use ed25519_dalek::SigningKey;
use std::{net::TcpListener, path::{Path, PathBuf}, sync::{Arc, Mutex}, time::Duration};
type R<T> = Result<T, String>;

/// Entry records are padded to a multiple of this: the size of the encrypted piece must not reveal the page or the answer.
pub const PAD: usize = 256;
/// The site's identity towards the guards; derived from the site's secret key, so it need not be stored separately.
pub fn key(site: &[u8; 32]) -> SigningKey { SigningKey::from_bytes(&crate::web::hash(&[b"zkp-guard-v1", site])) }

/// The party whose own number is given by `also`; a guard has no log of its own.
struct Plain(Option<&'static str>);
impl Voice for Plain { fn tip(&self) -> u64 { 0 } fn mute(&mut self, why: Option<&'static str>) { self.0 = why; } }

fn listen(net: Arc<Network>, key: SigningKey, desk: Desk, l: TcpListener) {
    let (door, desk, key) = (Door::new(Limits::default()), Arc::new(desk), Arc::new(key));
    for s in l.incoming() {
        let Ok(s) = s else { door.relieve(); std::thread::sleep(Duration::from_millis(10)); continue };
        let Some(pass) = door.enter(s) else { continue };
        let (net, key, desk) = (net.clone(), key.clone(), desk.clone());
        std::thread::spawn(move || {
            let Ok(mut c) = Link::accept(Box::new(pass.s.clone()), &net.id, &key) else { return };
            let Ok(m) = c.hear() else { return };
            if !desk.serve(&mut c, &m, &pass) { let _ = c.say(&Msg::new("405 ONLY_GUARD")); }
        });
    }
}
fn place(net: &Network, key: &SigningKey) -> R<usize> { net.p.keys.iter().position(|k| *k == key.verifying_key()).ok_or("this key is not in the guard file".into()) }

/// Guard: copies only the site's log (first line). `log`: file name next to which the copy is written.
pub fn run(net: Network, key: SigningKey, log: &Path, l: TcpListener) -> R<()> {
    let (i, net) = (place(&net, &key)?, Arc::new(net));
    if i == 0 { return Err("the first line of the guard file is the site; it cannot be a guard".into()); }
    let eye = Witness::start(net.clone(), i, key.clone(), Arc::new(Mutex::new(Plain(None))), log, || 0)?;
    let copies = Copies::of(net.clone(), i, key.clone(), log, 1, &[0]);
    listen(net, key.clone(), Desk::with(eye, log, vec![], Some(copies)), l);
    Ok(())
}
/// The site's side
pub struct Guards { eye: Arc<Witness> }
impl Guards {
    /// `count`: number of the last record of `log` on disk. `l`: address the guards pull the log from.
    pub fn start(net: Network, key: SigningKey, log: &Path, count: impl Fn() -> u64 + Send + Sync + 'static, l: TcpListener) -> R<Guards> {
        if place(&net, &key)? != 0 { return Err("the first line of the guard file must be this site".into()); }
        if net.p.n < 2 { return Err("no guards in the guard file".into()); }
        let net = Arc::new(net);
        let eye = Witness::start(net.clone(), 0, key.clone(), Arc::new(Mutex::new(Plain(None))), log, count)?;
        eye.strict();
        let desk = Desk::with(eye.clone(), log, vec![PathBuf::from(log)], None);
        std::thread::spawn(move || listen(net, key, desk, l));
        Ok(Guards { eye })
    }
    /// Is the log up to date? At startup waits briefly for the guards.
    pub fn ready(&self) -> bool { self.eye.wait(Duration::from_secs(5)) }
    /// Is everything written so far at enough guards?
    pub fn kept(&self) -> bool { self.eye.hold(Duration::from_secs(8)) }
}
