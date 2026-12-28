//! Detecting damage to a relay's log. Each record ends with a short hash that also covers all earlier records, and a sequence number (`#` + 16 + 12 hex digits): a changed digit,
//! or a deleted, inserted or moved line is caught at startup. It is keyless: no protection against someone who rewrites the file on purpose.
//! If **whole records** are removed from the end, a valid chain remains; the number lets the other relays reveal that (`witness.rs`).
//! The number counts the records written over the relay's lifetime and never decreases: the last record of a compacted file carries the number of the last one before compaction.
use sha2::{Digest, Sha256};
use std::{fs::{File, OpenOptions}, io::{Error, ErrorKind, Result, Write}, path::Path};

const END: &[u8] = b"\n\n";
/// `sealed`: was a hashed record seen? A file from v0.96 or earlier starts without hashes; the first hashed record covers those too, and no unhashed record is accepted after it.
#[derive(Clone, Default, PartialEq, Debug)]
pub struct Chain { h: [u8; 32], sealed: bool, /** number of the last record */ pub n: u64 }
const SUM: usize = 28;
/// v0.97's hash: without a number
const OLD: usize = 16;
impl Chain {
    /// after `lines` records are written, the last number should be `last`
    pub fn ending(last: u64, lines: usize) -> Chain { Chain { n: last.saturating_sub(lines as u64), ..Default::default() } }
    /// `body`: the record without its trailing empty line
    fn next(&mut self, body: &[u8], old: bool) -> String {
        self.n += 1;
        let h = Sha256::new().chain_update(self.h).chain_update(body);
        self.h = if old { h } else { h.chain_update(self.n.to_be_bytes()) }.finalize().into();
        let sum = crate::wire::hex(&self.h[..8]);
        if old { sum } else { format!("{sum}{:012x}", self.n) }
    }
    /// Appends records ending in an empty line to `out` with their hashes.
    pub fn seal(&mut self, records: &str, out: &mut String) {
        for r in records.split_inclusive("\n\n") {
            let body = &r[..r.len() - 1];
            let sum = self.next(body.as_bytes(), false);
            self.sealed = true;
            for x in [body, "#", &sum, "\n\n"] { out.push_str(x); }
        }
    }
    /// Checks and strips the hashes; `b` must consist of complete records. Keeps no second copy.
    pub fn open(&mut self, mut b: Vec<u8>) -> Result<String> {
        let (mut at, mut to, mut n) = (0, 0, 0);
        while at < b.len() {
            n += 1;
            let bad = |why: &str| Error::new(ErrorKind::InvalidData, format!("record {n} {why}"));
            let end = at + b[at..].windows(2).position(|w| w == END).ok_or_else(|| bad("is incomplete"))?;
            let line = at + b[at..end].iter().rposition(|c| *c == b'\n').map_or(0, |i| i + 1);
            let body = if b[line] == b'#' && line > at { line } else { end + 1 };
            let old = body != line || end - line == OLD + 1;
            // a compacted file does not start at 1: the first number is taken from the file, and the hash covers it too
            if n == 1 && !old && self.n == 0 { self.n = std::str::from_utf8(&b[line + 1..end]).ok().and_then(|s| u64::from_str_radix(s.get(OLD..)?, 16).ok()).and_then(|x| x.checked_sub(1)).ok_or_else(|| bad("damaged"))?; }
            let sum = self.next(&b[at..body], old);
            if body == line {
                if b[line + 1..end] != *sum.as_bytes() { return Err(bad("is damaged, or a record before it is missing, extra or moved")); }
                self.sealed = true;
            } else if self.sealed { return Err(bad("has no hash")); }
            let len = body - at;
            b.copy_within(at..body, to);
            b[to + len] = b'\n';
            (at, to) = (end + 2, to + len + 1);
        }
        b.truncate(to);
        String::from_utf8(b).map_err(|_| Error::new(ErrorKind::InvalidData, "is not text"))
    }
}
/// The opened file. `mend`: if `Some(x)`, the file must be cut to `good` bytes and `x` appended.
pub struct Read { pub text: String, pub chain: Chain, pub good: u64, pub mend: Option<&'static str> }
/// A last record not ending in an empty line is an unfinished write and is dropped: its answer was never given. But if its hash is complete, so is the record, and its answer may have been given; it is kept.
/// Otherwise damage to the file's last byte would silently forget the last approved vote.
pub fn read(path: &Path) -> Result<Read> {
    let named = |e: Error| Error::new(e.kind(), format!("{}: {e}", path.display()));
    let (mut b, mut tail) = crate::wire::whole_bytes(path, "\n\n")?;
    let (mut chain, mut good, mut mend) = (Chain::default(), b.len() as u64, (!tail.is_empty()).then_some(""));
    let sum = tail.windows(2).rposition(|w| w == b"\n#").map(|i| i + 2 + SUM).filter(|n| *n <= tail.len());
    if let Some(n) = sum {
        if !END.starts_with(&tail[n..]) { return Err(named(Error::new(ErrorKind::InvalidData, "the ending of the last record is damaged"))); }
        tail.truncate(n);
        good += n as u64;
        mend = Some("\n\n");
        b.extend(tail);
        b.extend(END);
    }
    Ok(Read { text: chain.open(b).map_err(named)?, chain, good, mend })
}
/// The only line of a file whose records were all deleted; it just carries the number.
pub const NONE: &str = "N";
/// With no hashed record at all, the file is old (or its first record is unfinished). Old lines do not start with `#`.
fn plain(path: &Path) -> Result<bool> {
    match std::fs::read(path) { Ok(b) => Ok(!b.windows(2).any(|w| w == b"\n#")), Err(e) if e.kind() == ErrorKind::NotFound => Ok(true), Err(e) => Err(Error::new(e.kind(), format!("{}: {e}", path.display()))) }
}
/// Lines of a line log; does not touch the file, so it can be read while the writing process has it open.
pub fn lines(path: &Path) -> Result<Vec<String>> {
    let t = if plain(path)? { crate::wire::whole(path, "\n")?.0 } else { read(path)?.text };
    Ok(t.lines().filter(|l| !l.is_empty() && *l != NONE).map(String::from).collect())
}
/// A log file appended line by line (ballot box, a site's used proofs): each append is a single hashed record. An old file without hashes is converted at startup.
pub struct Book { path: std::path::PathBuf, f: File, c: Chain, len: u64, /** a write error that could not be undone: the end of the file is uncertain */ torn: bool, /** the new file being prepared, its chain and size */ next: Option<(File, Chain, u64)> }
impl Book {
    /// Returns the log and its text without hashes. In the text, records are separated by empty lines.
    pub fn open(path: &Path) -> Result<(Book, String)> {
        if plain(path)? {
            let (t, _) = crate::wire::whole(path, "\n")?;
            let lines: Vec<_> = t.lines().filter(|l| !l.is_empty()).map(|l| format!("{l}\n")).collect();
            let f = OpenOptions::new().create(true).append(true).open(path)?;
            let mut b = Book { path: path.into(), f, c: Chain::default(), len: 0, torn: false, next: None };
            if lines.is_empty() { b.f.set_len(0)?; } else { b.rewrite(&lines)?; }
            return Ok((b, t));
        }
        let r = read(path)?;
        let mut f = OpenOptions::new().append(true).open(path)?;
        if let Some(x) = r.mend { f.set_len(r.good)?; f.write_all(x.as_bytes())?; f.sync_all()?; }
        let len = f.metadata()?.len();
        Ok((Book { path: path.into(), f, c: r.chain, len, torn: false, next: None }, r.text))
    }
    /// Number of the last record
    pub fn count(&self) -> u64 { self.c.n }
    /// Returns once on disk. On error the unfinished part is removed; if that fails, the log never writes again.
    /// `lines`: a record ending in `\n` with no empty line
    pub fn add(&mut self, lines: &str) -> Result<()> {
        debug_assert!(lines.ends_with('\n') && !lines.contains("\n\n") && !lines.starts_with('\n'));
        if self.torn { return Err(Error::new(ErrorKind::Other, "the previous write was left unfinished")); }
        if self.f.metadata()?.len() != self.len { return Err(Error::new(ErrorKind::Other, format!("{}: the file was changed by someone else", self.path.display()))); }
        let (mut c, mut out) = (self.c.clone(), String::new());
        c.seal(&format!("{lines}\n"), &mut out);
        if let Err(e) = self.f.write_all(out.as_bytes()).and_then(|_| self.f.sync_data()) { self.torn = self.f.set_len(self.len).is_err(); return Err(e); }
        self.len += out.len() as u64;
        self.c = c;
        if let Some((f, c, n)) = &mut self.next {
            let mut out = String::new();
            c.seal(&format!("{lines}\n"), &mut out);
            // if it cannot be written only the compaction is abandoned: the record is in the old file
            if f.write_all(out.as_bytes()).is_ok() { *n += out.len() as u64; } else { self.next = None; }
        }
        Ok(())
    }
    /// Rewrites the file; the number of the last record does not change. If interrupted, the old file remains.
    pub fn rewrite(&mut self, records: &[String]) -> Result<()> { self.begin(records)?; self.finish() }
    /// Writes the new file next to the old one. Records added before `finish` go to both; the old one is still the valid one.
    pub fn begin(&mut self, records: &[String]) -> Result<std::path::PathBuf> {
        self.next = None;
        let mut tmp = self.path.clone().into_os_string();
        tmp.push(".tmp");
        let (mut c, mut out) = (Chain::ending(self.c.n, records.len()), String::new());
        for r in records { c.seal(&format!("{r}\n"), &mut out); }
        // an empty file would forget the number, and the relay would think it is behind
        if records.is_empty() && self.c.n > 0 { c = Chain::ending(self.c.n, 1); c.seal(&format!("{NONE}\n\n"), &mut out); }
        let _ = std::fs::remove_file(&tmp); // the identity of an unfinished old file must not pass to the new one
        let mut f = OpenOptions::new().create_new(true).append(true).open(&tmp)?;
        f.set_permissions(self.f.metadata()?.permissions())?;
        f.write_all(out.as_bytes())?;
        f.sync_all()?;
        self.next = Some((f, c, out.len() as u64));
        Ok(tmp.into())
    }
    pub fn finish(&mut self) -> Result<()> {
        let (f, c, len) = self.next.take().ok_or(Error::new(ErrorKind::Other, "no prepared file"))?;
        let mut tmp = self.path.clone().into_os_string();
        tmp.push(".tmp");
        f.sync_all()?;
        std::fs::rename(&tmp, &self.path)?;
        (self.f, self.c, self.len, self.torn) = (f, c, len, false);
        crate::relay::sync_dir(&self.path)
    }
}
