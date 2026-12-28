//! The parts of opening a page with a proof (ms), on one machine.
use std::{collections::HashMap, time::Instant};
use zkproto::{lang::*, zk};
fn main() {
    let t = |n: &str, f: &mut dyn FnMut()| { let mut v: Vec<f64> = (0..7).map(|_| { let s = Instant::now(); f(); s.elapsed().as_secs_f64() * 1e3 }).collect(); v.sort_by(f64::total_cmp); println!("{n:28} {:7.0}", v[3]); };
    let l = Lang::parse(AGE).unwrap();
    let mut b = vec![];
    t("setup (site, once)", &mut || b = setup(&l).unwrap());
    println!("key {} KB", b.len() / 1024);
    let mut k = None;
    t("decode the key", &mut || k = keys(&b));
    let k = k.unwrap();
    for n in [100u64, 16384] {
        let leaves: Vec<_> = (0..n).map(|i| card(id(i.into()), &[1990])).collect();
        let c = Circuit::empty(l.clone());
        let mut c = c; c.x.secret = HashMap::from([("me".into(), 5.into()), ("born".into(), 1990.into())]); c.x.public = vec![2008.into()];
        let mut s = None;
        t(&format!("solve the condition, {n} members"), &mut || s = Some(c.clone().solve(&leaves).unwrap()));
        t(&format!("  of which the tree"), &mut || { zk::tree(&leaves, Some(5)); });
        t("proof and its own check", &mut || { prove(&k, s.clone().unwrap()).unwrap(); });
    }
}
