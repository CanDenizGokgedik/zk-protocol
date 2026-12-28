//! Two applications other than payments: an anonymous vote, and an age proof that does not show the birth year. There are no accounts, balances or collateral.
use ark_bn254::Fr;
use std::{sync::Mutex, time::Instant};
use zkproto::{apps::*, client::Net, relay::*, run::{self, Program}, wire::*, zk};
struct Mem(Vec<Mutex<Relay>>);
impl Net for Mem { fn call(&self, i: usize, m: &Msg) -> Option<Msg> { Some(Relay::serve(&self.0[i], m)) } }
fn main() {
    let sk: Vec<_> = (0..4u8).map(|i| ed25519_dalek::SigningKey::from_bytes(&[i + 1; 32])).collect();
    let p = Params { n: 4, f: 1, q: 3, cap: 1 << zk::DEPTH, fee: 4, seals: None, tokens: vec![], keys: sk.iter().map(|k| k.verifying_key()).collect(), genesis: Default::default() };
    let net = Mem(sk.into_iter().enumerate().map(|(i, k)| Mutex::new(Relay::new(i, k, p.clone()))).collect());
    let ms = |t: Instant| t.elapsed().as_secs_f64() * 1e3;

    let g = Program::new(Vote::empty());
    println!("VOTE    zkp://net/{}  (key {} bytes)", g.id(), g.vk.len());
    let members: Vec<_> = (1..=5u64).map(|i| member(i.into())).collect();
    for (who, choice) in [(1u64, 1u64), (2, 1), (3, 2), (3, 1)] {
        let (root, path) = zk::tree(&members, Some(who as usize - 1));
        let v = Vote { sk: who.into(), path, root, poll: 2026.into(), until: 4, choice: choice.into() };
        let t = Instant::now(); let pf = zk::prove(&g.keys, v.clone()); let a = ms(t);
        let t = Instant::now();
        match run::run(&net, &p, &g.vk, &pf, 4, &v.nul(), &v.data()) {
            Ok(m) => { run::check(&p, &m).unwrap(); println!("  vote {choice}: accepted, mark {}…  proof {a:.0} ms, approval {:.0} ms", &fr(v.nul()[0])[..8], ms(t)); }
            Err(e) => println!("  vote {choice}: refused, {}", e.0[0].head),
        }
    }
    let g = Program::new(Age::empty());
    println!("AGE     zkp://net/{}", g.id());
    let (root, path) = zk::tree(&[card(member(9.into()), 1990)], Some(0));
    let a = Age { sk: Fr::from(9), born: 1990, path, root, limit: 2008, ask: 123.into(), until: 1 };
    let m = run::run(&net, &p, &g.vk, &zk::prove(&g.keys, a.clone()), 1, &[], &a.data()).unwrap();
    println!("  \"I was born in 2008 or earlier\": {} (the year is not in the certificate)", if run::check(&p, &m).is_ok() { "verified" } else { "invalid" });
}
