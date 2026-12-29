//! Text message: `COMMAND zkp://net/path`, `name: value` lines, an empty line.
use ark_bn254::Fr;
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Read, Write};

#[derive(Clone, Debug, Default)]
pub struct Msg { pub head: String, pub f: BTreeMap<String, String> }
impl Msg {
    pub fn new(head: &str) -> Self { Msg { head: head.into(), ..Default::default() } }
    pub fn with(mut self, k: &str, v: impl Into<String>) -> Self { self.f.insert(k.into(), v.into()); self }
    pub fn get(&self, k: &str) -> Result<&str, String> { self.f.get(k).map(|s| s.as_str()).ok_or(format!("400 MISSING {k}")) }
    pub fn fr(&self, k: &str) -> Result<Fr, String> { unfr(self.get(k)?).ok_or(format!("400 BAD {k}")) }
    pub fn frs(&self, k: &str) -> Result<Vec<Fr>, String> {
        self.get(k)?.split(',').filter(|s| !s.is_empty()).map(|s| unfr(s).ok_or(format!("400 BAD {k}"))).collect()
    }
    pub fn encode(&self) -> String {
        let mut s = format!("{}\n", self.head);
        for (k, v) in &self.f { s += &format!("{k}: {v}\n"); }
        s + "\n"
    }
    pub fn parse(s: &str) -> Option<Msg> {
        let mut l = s.lines();
        let mut m = Msg::new(l.next()?);
        for x in l.take_while(|x| !x.is_empty()) {
            let (k, v) = x.split_once(": ")?;
            if m.f.insert(k.into(), v.into()).is_some() { return None; } // a repeated field would be ambiguous
        }
        Some(m)
    }
}
pub fn hex(b: &[u8]) -> String {
    let mut s = String::with_capacity(2 * b.len());
    for x in b { for d in [x >> 4, x & 15] { s.push(b"0123456789abcdef"[d as usize] as char); } }
    s
}
pub fn unhex(s: &str) -> Option<Vec<u8>> {
    let d = |c: u8| (c as char).to_digit(16).map(|x| x as u8); // a sign (`+f`) is not a digit
    if !s.len().is_multiple_of(2) { return None; }
    s.as_bytes().chunks(2).map(|c| Some(d(c[0])? << 4 | d(c[1])?)).collect()
}
/// Short form of the text: long hex runs inside it are stored in binary. `unpack` returns the same text byte for byte.
/// Pieces: length (LEB128, lowest bit 1 means binary), then the bytes.
pub fn pack(t: &str) -> Box<[u8]> {
    let (t, mut o, mut i, mut from) = (t.as_bytes(), vec![], 0, 0);
    fn put(o: &mut Vec<u8>, b: &[u8], bin: u64) {
        let mut n = (b.len() as u64) << 1 | bin;
        while n > 127 { o.push(n as u8 | 128); n >>= 7; }
        o.push(n as u8);
        o.extend(b);
    }
    while i < t.len() {
        let run = t[i..].iter().take_while(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f')).count() & !1; // upper case would not round-trip
        if run < 16 { i += run.max(1); continue; }
        if from < i { put(&mut o, &t[from..i], 0); }
        put(&mut o, &unhex(std::str::from_utf8(&t[i..i + run]).unwrap()).unwrap(), 1);
        i += run;
        from = i;
    }
    if from < t.len() { put(&mut o, &t[from..], 0); }
    o.into()
}
pub fn unpack(mut b: &[u8]) -> String {
    let mut o = String::new();
    while !b.is_empty() {
        let (mut n, mut s) = (0u64, 0);
        loop { let x = b[0]; b = &b[1..]; n |= ((x & 127) as u64) << s; s += 7; if x < 128 { break; } }
        let (x, rest) = b.split_at((n >> 1) as usize);
        if n & 1 == 1 { o += &hex(x); } else { o += std::str::from_utf8(x).unwrap(); }
        b = rest;
    }
    o
}
pub fn fr(x: Fr) -> String { let mut o = vec![]; x.serialize_compressed(&mut o).unwrap(); hex(&o) }
pub fn unfr(s: &str) -> Option<Fr> {
    let b = unhex(s)?;
    if b.len() != 32 { return None; }
    Fr::deserialize_compressed(&b[..]).ok()
}
pub fn frs(x: &[Fr]) -> String { x.iter().map(|v| fr(*v)).collect::<Vec<_>>().join(",") }

pub const MAX_MSG: u64 = 64 << 10;
pub fn read_msg(r: impl Read) -> Option<Msg> {
    let (mut s, mut r) = (String::new(), BufReader::new(r.take(MAX_MSG)));
    loop {
        let mut l = String::new();
        if r.read_line(&mut l).ok()? == 0 { return None; }
        if l == "\n" { return Msg::parse(&s); }
        s += &l;
    }
}
pub fn write_msg(mut w: impl Write, m: &Msg) -> std::io::Result<()> { w.write_all(m.encode().as_bytes()) }
/// The complete lines of an append-only log (the part ending in `end`), and whether a tail must be cut off after them. Only a missing file counts as empty:
/// if an unreadable or damaged log counted as empty, a relay would silently forget its votes and a site its used proofs.
pub fn whole(path: &std::path::Path, end: &str) -> std::io::Result<(String, bool)> {
    let (b, tail) = whole_bytes(path, end)?; // an interrupted write may end in the middle of a character: cut first, decode after
    Ok((String::from_utf8(b).map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidData, format!("{}: damaged log", path.display())))?, !tail.is_empty()))
}
/// `whole`, not decoded; the second value is the unfinished tail
pub fn whole_bytes(path: &std::path::Path, end: &str) -> std::io::Result<(Vec<u8>, Vec<u8>)> {
    use std::io::{Error, ErrorKind};
    let mut b = match std::fs::read(path) { Err(e) if e.kind() == ErrorKind::NotFound => vec![], b => b.map_err(|e| Error::new(e.kind(), format!("{}: {e}", path.display())))? };
    let n = b.windows(end.len()).rposition(|w| w == end.as_bytes()).map_or(0, |i| i + end.len());
    let tail = b.split_off(n);
    Ok((b, tail))
}
