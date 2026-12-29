//! 12 real TCP relays in 12 cities; RTT is estimated from distance and added as a delay when sending (NOT a real network measurement).
use ed25519_dalek::SigningKey;
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use zkproto::{client::*, geo::*, relay::*, wire::*, zk};

struct Tcp<'a> { addr: &'a [SocketAddr], city: Option<usize>, reach: u64 }
impl Net for Tcp<'_> {
    fn call(&self, i: usize, m: &Msg) -> Option<Msg> {
        if self.reach >> i & 1 == 0 { return None; }
        if let Some(c) = self.city { std::thread::sleep(Duration::from_secs_f64(rtt(c, i) / 1e3)); }
        let s = TcpStream::connect_timeout(&self.addr[i], Duration::from_secs(2)).ok()?;
        s.set_read_timeout(Some(Duration::from_secs(20))).ok()?;
        write_msg(&s, m).ok()?;
        read_msg(&s)
    }
}
fn serve(l: TcpListener, r: Arc<Mutex<Relay>>) {
    for s in l.incoming().flatten() {
        let r = r.clone();
        std::thread::spawn(move || {
            let _ = s.set_read_timeout(Some(Duration::from_secs(10)));
            if let Some(m) = read_msg(&s) { let a = Relay::serve(&r, &m); let _ = write_msg(&s, &a); }
        });
    }
}
fn ms(t: Instant) -> f64 { t.elapsed().as_secs_f64() * 1e3 }
fn avg(v: &[f64]) -> f64 { v.iter().sum::<f64>() / v.len().max(1) as f64 }
fn main() {
    let (n, f, q) = (12, 1, 3);
    let mut us: Vec<_> = (0..n).map(|_| Client::new(200)).collect();
    let sk: Vec<_> = (0..n).map(|_| { let mut b = [0u8; 32]; rand::RngCore::fill_bytes(&mut rand::rngs::OsRng, &mut b); SigningKey::from_bytes(&b) }).collect();
    let p = Params { n, f, q, cap: 1 << zk::DEPTH, fee: 4, seals: None, tokens: sk.iter().map(zkproto::token::public).collect(), keys: sk.iter().map(|k| k.verifying_key()).collect(), genesis: us.iter().map(|c| (c.acct(), c.commitment())).collect() };
    zk::k_spend(); zk::k_burn(); zk::k_roll_slots(); zk::k_roll_batch(); zk::k_claim(); zk::k_split(); zk::k_pass();
    let dir = std::env::temp_dir().join(format!("zkproto-demo-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let mut addr = vec![];
    for (i, k) in sk.into_iter().enumerate() {
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        addr.push(l.local_addr().unwrap());
        let r = Arc::new(Mutex::new(Relay::open(i, k, p.clone(), &dir.join(i.to_string())).unwrap()));
        std::thread::spawn(move || serve(l, r));
    }
    let lan = Tcp { addr: &addr, city: None, reach: p.all() };
    let com = committee(q);
    let names = |z: u64| (0..12).filter(|i| z >> i & 1 == 1).map(|i| C[i].0).collect::<Vec<_>>().join(", ");
    println!("n={n} f={f} weak approval={q}. Fixed committee: {}\n", names(com));

    let menu = menu(4, q);
    println!("shared menu: {}\n", menu.iter().map(|z| names(*z)).collect::<Vec<_>>().join(" | "));
    let modes = ["fixed committee (4)", "shared menu (4 zones)", "nearest 4", "nearest 8", "all (12)", "whole network, n-f = 11 approvals", "whole network, 7 approvals (fair)"];
    let zone = |m: usize, c: usize| match m {
        0 => com, 1 => pick_zone(&menu, &(0..n).map(|i| rtt(c, i)).collect::<Vec<_>>(), q).unwrap(),
        2 => mask(&near(c, p.all())[..4]), 3 => mask(&near(c, p.all())[..8]), _ => p.all() };
    // Five separate reservations; the last two modes share the same zone.
    let mut leaves = vec![];
    for m in 0..5 { for c in 0..n { leaves.push(us[c].reserve(&lan, &p, zone(m, c)).unwrap()); } }
    let t = Instant::now();
    let got = us[0].shared_set(&lan, &p, RESERVED, &leaves).unwrap();
    println!("shared list: {} reservations, {:.0} ms (network without delay)", got.leaves.len(), ms(t));
    let t = Instant::now();
    us[0].refresh(&lan, &p, &[&got]).unwrap();
    println!("shared list of roots: {} roots, {:.0} ms", us[0].anchors.as_ref().unwrap().len(), ms(t));
    let (leaves, anchors) = (got.leaves, us[0].anchors.clone());
    for c in &mut us { c.anchors = anchors.clone(); }
    let t = Instant::now();
    let msgs: Vec<_> = (0..7).map(|m| (0..n).map(|c| {
        let (ri, slot) = if m >= 5 { (4, 12 - m) } else { (m, 0) };
        us[c].resv[ri].slots[slot].used = true;
        us[c].spend_msg(ri, slot, &format!("{m}/{c}"), &leaves).unwrap()
    }).collect::<Vec<_>>()).collect();
    for s in &msgs[0][0].3 { s.upload(&lan, &(0..n).collect::<Vec<_>>()); }
    println!("SPEND proof: mean {:.0} ms; message {} bytes (set of {})", ms(t) / 84., msgs[0][0].0.encode().len(), leaves.len());
    println!("\n{:<22}{:>9}{:>16}{:>22}{:>24}", "zone", "collateral", "approval (avg/max)", "finality (total)", "with 5 cities cut off");
    for m in 0..7 {
        let (mut lat, mut fin, mut cut) = (vec![], vec![], 0);
        for c in 0..n {
            let z = zone(m, c);
            // 7: the smallest quorum that prevents double spending without collateral, floor((n+f)/2)+1
            let need = match m { 5 => p.strong(), 6 => (n + p.f) / 2 + 1, _ => q };
            let who = near(c, z);
            let (msg, stmt, x, sets) = &msgs[m][c];
            // The partition first: only the nearest 5 relays are reachable. Retrying is safe (same event).
            let part = Tcp { addr: &addr, city: None, reach: mask(&near(c, p.all())[..5]) };
            if collect(&part, &p, &who, msg, stmt).0.len() >= need { cut += 1; }
            let wan = Tcp { addr: &addr, city: Some(c), reach: p.all() };
            let t = Instant::now();
            // The whole zone is asked; times are when the `need`-th approval and the approval needed for finality arrive.
            let end = if m >= 5 { need } else { p.fin(z.count_ones() as usize) };
            let sigs = collect_set(&wan, &p, &who, msg, stmt, sets, &mut |k| {
                if k == need { lat.push(ms(t)); }
                if k == end { fin.push(ms(t)); }
            }).0;
            assert!(sigs.len() >= end);
            if m < 5 { us[c].finalize(&lan, &p, &Pending { ri: m, i: 0, m: msg.clone(), stmt: stmt.clone(), x: *x, sigs, sets: sets.clone() }).unwrap(); }
        }
        let k = if m >= 5 { 1 } else { p.k(zone(m, 0).count_ones() as usize) };
        println!("{:<22}{:>8}x{:>9.0}/{:<4.0}ms{:>19.0} ms{:>20}/12", modes[m], k, avg(&lat), lat.iter().cloned().fold(0., f64::max), avg(&fin), cut);
    }
    for c in &mut us { c.anchors = None; } // from here on with lists built by hand: this measures time, the roots are visible
    let mut fins = vec![];
    for m in 0..5 { fins.push(zk::closed(msgs[m][0].0.fr("nf").unwrap(), false)); }
    let t = Instant::now();
    fins.extend(us[0].close(&lan, &p, 1, &leaves));
    println!("\nBURN (8 slots): {:.0} ms", ms(t));
    let t = Instant::now();
    let (_, leaf) = us[0].roll(&lan, &p, Some(1), zone(1, 0), &leaves, &fins).unwrap();
    println!("ROLL (close + reopen, shared menu zone): {:.0} ms", ms(t));
    // 5 payments to someone without an account; the first collection opens it.
    let (mut bob, mut set) = (Client::join(), leaves.clone());
    set.push(leaf);
    Set::new(RESERVED, &set).upload(&lan, &(0..n).collect::<Vec<_>>());
    let wan = Tcp { addr: &addr, city: Some(0), reach: p.all() };
    let mut lat = vec![];
    for i in 0..5 {
        let bill = bob.invoice();
        us[0].prepare(5, i, &set).unwrap();
        if i == 0 { for s in &us[0].resv[5].slots[0].ready.as_ref().unwrap().sets { s.upload(&lan, &(0..n).collect::<Vec<_>>()); } } // with a shared list the relays already know this
        let t = Instant::now();
        let slip = us[0].pay(&wan, &p, 5, i, &bill, 1, &set, &mut || lat.push(ms(t))).unwrap();
        bob.accept(&lan, &p, &slip).unwrap();
    }
    println!("payment latencies: {}", lat.iter().map(|x| format!("{x:.0}")).collect::<Vec<_>>().join(" "));
    let paid: Vec<_> = bob.inbox.iter().map(|x| x.1).collect();
    let t = Instant::now();
    let got = bob.claim(&lan, &p, &paid).unwrap();
    println!("PAYMENT: finality for the receiver mean {:.0} ms; CLAIM opening the account {:.0} ms, after the fee {got} of 5 units", avg(&lat), ms(t));
    // Second half of the old way: a new reservation after collecting (empty since the balance is too low; message and time are of the same kind)
    let t = Instant::now();
    bob.reserve(&lan, &p, 0).unwrap();
    println!("old way: reservation step after collecting {:.0} ms", ms(t));
    // New way: the payment is bound to a menu zone chosen by the receiver and spent without collecting.
    let (mut prep, mut lat) = (vec![], vec![]);
    for i in 5..8 {
        let bill = bob.invoice_in(&p, zone(1, 0)).unwrap();
        let slip = us[0].pay(&lan, &p, 5, i, &bill, 1, &set, &mut || ()).unwrap();
        bob.accept(&lan, &p, &slip).unwrap();
        let leaf = bob.inbox.last().unwrap().1;
        let t = Instant::now();
        bob.hurry(leaf); // time is measured here; in real use a note waits up to a day
        bob.prepare_pass(leaf, &[leaf]).unwrap();
        prep.push(ms(t));
        for s in bob.ready_sets(leaf) { s.upload(&lan, &(0..n).collect::<Vec<_>>()); }
        let shop = us[1].invoice();
        let t = Instant::now();
        let slip = bob.pass(&wan, &p, leaf, &shop, 1, &[leaf], &mut || lat.push(ms(t))).unwrap();
        us[1].accept(&lan, &p, &slip).unwrap();
    }
    println!("RESPENDING (PASS): preparation mean {:.0} ms, approval at payment time mean {:.0} ms", avg(&prep), avg(&lat));
    let _ = std::fs::remove_dir_all(&dir);
}
