//! The relay's door: a limited number of connections. When full, a newcomer is not turned away; the address with the most connections loses its oldest
//! connection still waiting without a request. An honest client sends its request within a round trip or two, so it finds a place even arriving after an attacker who just waits.
use crate::{link::Wire, web::{recv, send}};
use std::{collections::{BTreeMap, HashMap}, io::{ErrorKind, Read, Result, Write}, net::{IpAddr, Shutdown, TcpStream}, sync::{atomic::{AtomicUsize, Ordering::SeqCst}, Arc, Mutex}, time::{Duration, Instant}};

/// `busy`: connections; `carry`: how many of them are carried for others; `life`: longest duration of a conversation
#[derive(Clone, Copy)]
pub struct Limits { pub busy: usize, pub carry: usize, pub life: Duration, /** largest size of the ballot box (bytes), shared among openers */ pub room: usize, /** an answer is given once its record number is on the disks of the other relays (`witness.rs`) */ pub strict: bool, /** keep encrypted copies of the others' logs (`copy.rs`) */ pub copies: bool }
impl Default for Limits { fn default() -> Self { Limits { busy: 256, carry: 128, life: Duration::from_secs(60), room: crate::ballot::FULL, strict: false, copies: false } } }

/// TCP connection with a deadline fixed at the start: the other side cannot stretch it by sending byte by byte.
#[derive(Clone)]
pub struct Timed { s: Arc<TcpStream>, end: Instant, quiet: Duration }
impl Timed {
    pub fn new(s: TcpStream, end: Instant) -> Self { Timed { s: Arc::new(s), end, quiet: Duration::MAX } }
    /// Also gives up when nothing moves for `quiet`.
    pub fn quiet(self, quiet: Duration) -> Self { Timed { quiet, ..self } }
    fn left(&self) -> Result<Option<Duration>> { self.end.checked_duration_since(Instant::now()).filter(|d| !d.is_zero()).map(|d| Some(d.min(self.quiet))).ok_or(ErrorKind::TimedOut.into()) }
}
impl Read for Timed { fn read(&mut self, b: &mut [u8]) -> Result<usize> { self.s.set_read_timeout(self.left()?)?; (&*self.s).read(b) } }
impl Write for Timed {
    fn write(&mut self, b: &[u8]) -> Result<usize> { self.s.set_write_timeout(self.left()?)?; (&*self.s).write(b) }
    fn flush(&mut self) -> Result<()> { Ok(()) }
}
impl Wire for Timed { fn put(&mut self, b: &[u8]) -> Result<()> { send(self, b) } fn get(&mut self) -> Result<Vec<u8>> { recv(self, crate::link::MAX) } }

struct Seat { who: IpAddr, since: Instant, state: State, carry: bool, s: Vec<Timed> }
pub struct Door { lim: Limits, st: Mutex<BTreeMap<u64, Seat>>, next: AtomicUsize, threads: AtomicUsize }
/// The place of a connection; freed when dropped.
pub struct Pass { door: Arc<Door>, id: u64, pub s: Timed }
impl Drop for Pass { fn drop(&mut self) { self.door.st.lock().unwrap().remove(&self.id); self.door.threads.fetch_sub(1, SeqCst); } }

/// Address counted as one person: a /64 for IPv6
fn group(a: IpAddr) -> IpAddr { match a.to_canonical() { IpAddr::V6(x) => IpAddr::V6((u128::from(x) >> 64 << 64).into()), x => x } }
/// What are we waiting for from the other side? The order is the eviction order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum State { /** waiting for a message from the client */ Idle, /** the client has sent; waiting for another relay's answer to the carried message */ Routed, /** the request is being processed here; not evicted */ Working }
/// Connection to evict: (address, start, state)
fn victim(v: &[(IpAddr, Instant, State)]) -> Option<usize> {
    let mut n = HashMap::new();
    for x in v { *n.entry(x.0).or_insert(0usize) += 1; }
    (0..v.len()).filter(|i| v[*i].2 != State::Working).min_by_key(|i| (v[*i].2, std::cmp::Reverse(n[&v[*i].0]), v[*i].1))
}
impl Door {
    pub fn new(lim: Limits) -> Arc<Door> { Arc::new(Door { lim, st: Mutex::new(BTreeMap::new()), next: AtomicUsize::new(0), threads: AtomicUsize::new(0) }) }
    fn evict(st: &mut BTreeMap<u64, Seat>, carry: bool) -> bool {
        let ids: Vec<_> = st.iter().filter(|(_, x)| x.carry || !carry).map(|(k, x)| (*k, (x.who, x.since, x.state))).collect();
        let Some(k) = victim(&ids.iter().map(|x| x.1).collect::<Vec<_>>()) else { return false };
        for s in st.remove(&ids[k].0).unwrap().s { let _ = s.s.shutdown(Shutdown::Both); }
        true
    }
    /// Makes room: when `accept` fails because file descriptors ran out
    pub fn relieve(&self) { Self::evict(&mut self.st.lock().unwrap(), false); }
    pub fn enter(self: &Arc<Self>, s: TcpStream) -> Option<Pass> {
        let who = group(s.peer_addr().ok()?.ip());
        let mut st = self.st.lock().unwrap();
        // evicted ones count until their threads have closed
        if self.threads.load(SeqCst) >= 2 * self.lim.busy || (st.len() >= self.lim.busy && !Self::evict(&mut st, false)) { return None; }
        let (id, s) = (self.next.fetch_add(1, SeqCst) as u64, Timed::new(s, Instant::now() + self.lim.life));
        st.insert(id, Seat { who, since: Instant::now(), state: State::Idle, carry: false, s: vec![s.clone()] });
        self.threads.fetch_add(1, SeqCst);
        Some(Pass { door: self.clone(), id, s })
    }
}
impl Pass {
    /// False if the connection was dropped to make room in the meantime.
    pub fn state(&self, s: State) -> bool {
        let mut st = self.door.st.lock().unwrap();
        let Some(x) = st.get_mut(&self.id) else { return false };
        (x.state, x.since) = (s, Instant::now());
        true
    }
    /// Takes a carrying place. `to`: connection to the other relay; closed as well on eviction.
    pub fn carry(&self, to: TcpStream) -> Option<Timed> {
        let mut st = self.door.st.lock().unwrap();
        if st.values().filter(|x| x.carry).count() >= self.door.lim.carry && !Door::evict(&mut st, true) { return None; }
        let x = st.get_mut(&self.id)?; // may have been evicted while waiting
        let t = Timed::new(to, self.s.end);
        (x.carry, x.since) = (true, Instant::now());
        x.s.push(t.clone());
        Some(t)
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn the_crowded_address_pays_first() {
        let t = Instant::now();
        let at = |ip: &str, ms, free| (group(ip.parse().unwrap()), t + Duration::from_millis(ms), if free { State::Idle } else { State::Working });
        // the oldest of the crowded address, not an old visitor with a single connection
        assert_eq!(victim(&[at("1.1.1.1", 0, true), at("2.2.2.2", 5, true), at("2.2.2.2", 3, true)]), Some(2));
        // one that has sent a request is not evicted
        assert_eq!(victim(&[at("1.1.1.1", 0, false), at("2.2.2.2", 3, false), at("2.2.2.2", 5, true)]), Some(2));
        assert_eq!(victim(&[at("2.2.2.2", 3, false), at("2.2.2.2", 5, false), at("1.1.1.1", 9, true)]), Some(2));
        assert_eq!(victim(&[at("1.1.1.1", 0, false)]), None);
        // a carry waiting for an answer goes after an idle one, but it can go: a malicious relay cannot hold places by not answering
        let wait = |ms| (group("2.2.2.2".parse().unwrap()), t + Duration::from_millis(ms), State::Routed);
        assert_eq!(victim(&[wait(0), wait(1), at("1.1.1.1", 9, true)]), Some(2));
        assert_eq!(victim(&[at("1.1.1.1", 0, false), wait(4), wait(1)]), Some(2));
        // in IPv6 a /64 is one address; the IPv6 spelling of an IPv4 address is that same address
        assert_eq!(victim(&[at("2001:db8:0:1::1", 0, true), at("2001:db8:0:2::1", 1, true), at("2001:db8:0:2:ffff::9", 2, true)]), Some(1));
        assert_eq!(group("::ffff:1.2.3.4".parse().unwrap()), group("1.2.3.4".parse().unwrap()));
    }
}
