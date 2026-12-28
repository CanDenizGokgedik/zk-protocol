//! Map for the experiments: 12 cities, round-trip times **estimated** from distance, and zone selection. Not a measurement.

pub const C: [(&str, f64, f64); 12] = [("Istanbul", 41., 29.), ("Frankfurt", 50., 9.), ("London", 51.5, 0.), ("NewYork", 40.7, -74.),
    ("SanFran", 37.8, -122.), ("SaoPaulo", -23.5, -46.6), ("Johannesburg", -26., 28.), ("Mumbai", 19., 73.),
    ("Singapore", 1.3, 103.8), ("Tokyo", 35.7, 139.7), ("Sydney", -33.9, 151.2), ("Lagos", 6.5, 3.4)];
pub fn rtt(a: usize, b: usize) -> f64 {
    let r = f64::to_radians;
    let (p, l, q, m) = (r(C[a].1), r(C[a].2), r(C[b].1), r(C[b].2));
    let h = ((q - p) / 2.).sin().powi(2) + p.cos() * q.cos() * ((m - l) / 2.).sin().powi(2);
    2. * 6371. * h.sqrt().asin() / 100. + 5.
}
pub fn near(c: usize, set: u64) -> Vec<usize> {
    let mut v: Vec<_> = (0..12).filter(|i| set >> i & 1 == 1).collect();
    v.sort_by(|a, b| rtt(c, *a).total_cmp(&rtt(c, *b)));
    v
}
/// In the committee's favour: the 4 relays minimising mean latency.
pub fn committee(q: usize) -> u64 {
    let cost = |z: u64| (0..12).map(|c| rtt(c, near(c, z)[q - 1])).sum::<f64>();
    (0u64..1 << 12).filter(|z| z.count_ones() == 4).min_by(|a, b| cost(*a).total_cmp(&cost(*b))).unwrap()
}
/// Greedy choice: at each step, the zone of 4 that lowers mean latency the most.
pub fn menu(m: usize, q: usize) -> Vec<u64> {
    let mut v: Vec<u64> = vec![];
    for _ in 0..m {
        let cost = |z: u64| (0..12).map(|c| v.iter().chain([&z]).map(|z| rtt(c, near(c, *z)[q - 1])).fold(f64::MAX, f64::min)).sum::<f64>();
        let best = (0u64..1 << 12).filter(|z| z.count_ones() == 4).min_by(|a, b| cost(*a).total_cmp(&cost(*b))).unwrap();
        v.push(best);
    }
    v
}
