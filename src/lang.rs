//! A small proof language: the condition in a `.zk` file is compiled to a Groth16 circuit; the author does not need to know circuits.
//!
//!   secret born                     secret number from the card (`me`: the secret identity, always present)
//!   input choice "Which book?"      secret number the user types at that moment
//!   public limit                    public number given by whoever sets the rule
//!   list members                    an issuer's signed list (at most one)
//!   let x = born + 18               intermediate value
//!   member card(id(me), born)       this leaf is in the list
//!   assert born <= limit            condition
//!   output y = choice               value sent to the other side IN THE CLEAR
//!   tally choice 3                  a choice from 1..3 is sealed with the relays' joint key; only the totals are opened (`seal`)
//!   send amount                     a note to someone else: written to the receiver's one-time address
//!   give points                     a private note: the value is published as a commitment only its owner can open
//!   take points                     uses a note received in an earlier job once; whose note it is stays hidden
//!   unbanned                        none of this person's earlier marks is on the site's ban list (pages only)
//!   public p[4]                     array: p_1 .. p_4 (`input` too; `p[2][3]` = p_2_3)
//!   for i in 1..4: assert p[i] > 0  repeats the line for each value; `for i in 1..4, j in i+1..4: ..` nests
//!   pick(p, i), pick(q, i, j)       element at a secret index; indices start at 1, and the condition fails outside the array
//!   sum(p)                          sum of the array
//!   def age(y, year) = year - y     function; expanded where it is called, uses only its own values
//!   mark me                         one-time mark: H(expression, scope); the scope is set by the protocol, not by the other side
//!
//!   mark me times 3                 up to 3 marks per person and scope that cannot be linked; which one it is stays hidden (pages only)
//!
//! Expressions: + - *  == != < <= > >=  and or not  if(cond, a, b)  hash(..)  id(x)  card(identity, facts..)  div(a, b)  mod(a, b)  min(a, b)  max(a, b)  'text'
//! Numbers are field elements; both sides of `<` and the like must be below 2^64, otherwise no proof can be made.
//! `div` is integer division; if b is 0 no proof can be made (even in the branch of `if` that is not taken: both are computed).
//! A value derived from `me` cannot be an `output`: the secret identity and member number cannot leak through a bug or malice in the program.
//!
//! Public inputs are laid out as in `RUN`: `[until, marks.., (last week, note keys..), scope, ask, (list root), public.., output..]`.
use crate::{run, seal::{self, Pt, Sc}, zk::{self, h, hv, inp, root_var, wit, Path, Res, V}};
use ark_bn254::{Bn254, Fr};
use ark_ff::{BigInteger, PrimeField, Zero};
use ark_groth16::{prepare_verifying_key, Groth16, ProvingKey, VerifyingKey};
use ark_r1cs_std::{alloc::AllocVar, boolean::Boolean, eq::EqGadget, fields::FieldVar, R1CSVar};
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystem, ConstraintSystemRef, SynthesisError};
use ark_ec::AffineRepr;
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_snark::SNARK;
use std::collections::HashMap;

/// The built-in rules are written in this language too.
pub const MEMBER: &str = "secret born\nlist members\nmember card(id(me), born)\nmark me";
pub const AGE: &str = "secret born\npublic limit\nlist members\nmember card(id(me), born)\nassert born <= limit\nmark me";
pub const MAX_SRC: usize = 4096;
const MAX_NODES: usize = 12000;
/// Most public values of a program. Those that do not fit in the chain are bound through a single hash (`wide`).
pub const MAX_PUBLIC: usize = 256;
/// The size of an array and the last value of a loop can be at most this.
const MAX_INDEX: i64 = 999;
const MAX_DEEP: usize = 40;
/// An array for `pick` and `sum` has at most this many elements.
const MAX_PICK: usize = 256;
const MAX_SIZE: usize = 1 << 16;
/// `mark .. times n`: n is at most this.
const MAX_TIMES: u64 = 1000;
/// The secret number of the entry, 1..n. Not a name a program can write.
pub const TURN: &str = "#turn";

pub fn id(sk: Fr) -> Fr { h(1000, &[sk]) }
/// Leaf of a list. The number of facts is in the domain name: `card(k, a)` cannot be confused with `card(k, a, 0)`.
pub fn card(id: Fr, facts: &[u64]) -> Fr { h(card_dom(facts.len()), &[vec![id], facts.iter().map(|f| Fr::from(*f)).collect()].concat()) }
fn card_dom(n: usize) -> u64 { if n == 1 { 1002 } else { 1010 + n as u64 } }

#[derive(Clone, Debug)]
enum E { Num(Fr), Name(String), Op(&'static str, Box<E>, Box<E>), Call(String, Vec<E>) }
#[derive(Clone, Debug)]
enum S { Let(String, E), Assert(E), Member(E), Output(E), Mark(E), Tally(String), Give(Vec<E>), Send(Vec<E>), Take(Vec<String>), Unbanned }
/// A parsed program. `text` is the simplified text without comments: it is the program's identity and what the consent screen shows.
#[derive(Clone, Debug)]
pub struct Lang { pub text: String, pub secrets: Vec<String>, pub inputs: Vec<(String, String)>, pub publics: Vec<String>, pub outputs: Vec<String>, pub list: bool, /** has an `unbanned` line */ pub unbanned: bool, pub marks: usize, /** `mark .. times n`: n; 0 without it */ pub turns: u64, pub members: usize, /** the `tally` line: (value, number of options) */ pub tally: Option<(String, usize)>, /** the `give` and `send` lines in order; `true`: `send` */ pub gives: Vec<bool>, /** number of values of each `take` */ pub takes: Vec<usize>, lines: Vec<String>, /** the line of each `output` value */ told: Vec<String>, /** name of an array -> names of its values, in order */ pub(crate) arrays: HashMap<String, (String, Vec<String>)>, /** the public values do not fit: the proof's input is their hash */ pub wide: bool, defs: Defs, body: Vec<S>, /** the line and loop values each step of `body` came from */ from: Vec<String> }

#[derive(Clone, Debug, PartialEq)]
enum T { Num(u64), Text(String), Name(String), Sym(&'static str) }
fn tokens(s: &str) -> Result<Vec<T>, String> {
    let (c, mut i, mut o): (Vec<char>, _, _) = (s.chars().collect(), 0, vec![]);
    while i < c.len() {
        let from = i;
        if c[i] == ' ' { i += 1; continue; }
        if c[i] == '#' { break; }
        if c[i].is_ascii_digit() {
            while i < c.len() && c[i].is_ascii_alphanumeric() { i += 1; }
            o.push(T::Num(c[from..i].iter().collect::<String>().parse().map_err(|_| "damaged or too large number")?));
        } else if c[i].is_ascii_alphabetic() || c[i] == '_' {
            while i < c.len() && (c[i].is_ascii_alphanumeric() || c[i] == '_') { i += 1; }
            o.push(T::Name(c[from..i].iter().collect()));
        } else if c[i] == '\'' || c[i] == '"' {
            i += 1;
            while *c.get(i).ok_or("unclosed quote")? != c[from] { i += 1; }
            i += 1;
            o.push(T::Text(c[from + 1..i - 1].iter().collect()));
        } else {
            let two: String = c[i..(i + 2).min(c.len())].iter().collect();
            let k = ["==", "!=", "<=", ">=", "..", "<", ">", "+", "-", "*", "(", ")", "[", "]", ",", ":", "="].into_iter().find(|k| two.starts_with(k)).ok_or(format!("unexpected symbol: {:?}", c[i]))?;
            i += k.len();
            o.push(T::Sym(k));
        }
    }
    Ok(o)
}
/// `def`: name -> (names of its values, its expression). Expanded where it is called.
type Defs = HashMap<String, (Vec<String>, E)>;
fn weigh(e: &E, name: &impl Fn(&str) -> usize) -> usize { match e { E::Num(_) => 1, E::Name(n) => name(n), E::Op(_, a, b) => 1 + weigh(a, name) + weigh(b, name), E::Call(_, a) => 1 + a.iter().map(|x| weigh(x, name)).sum::<usize>() } }
fn depth(e: &E) -> usize { match e { E::Op(_, a, b) => 1 + depth(a).max(depth(b)), E::Call(_, a) => 1 + a.iter().map(depth).max().unwrap_or(0), _ => 1 } }
fn fill(e: &E, v: &HashMap<&String, &E>) -> E {
    match e { E::Num(n) => E::Num(*n), E::Name(n) => v[n].clone(), E::Op(k, a, b) => E::Op(k, Box::new(fill(a, v)), Box::new(fill(b, v))), E::Call(f, a) => E::Call(f.clone(), a.iter().map(|x| fill(x, v)).collect()) }
}
struct Parser<'a> { t: &'a [T], i: usize, left: &'a mut usize, defs: &'a Defs }
impl Parser<'_> {
    fn peek(&self) -> Option<&T> { self.t.get(self.i) }
    fn eat(&mut self, s: &str) -> bool { let y = match self.peek() { Some(T::Sym(k)) => *k == s, Some(T::Name(k)) => k == s && ["and", "or", "not"].contains(&s), _ => false }; self.i += y as usize; y }
    fn need(&mut self, s: &str) -> Result<(), String> { if self.eat(s) { Ok(()) } else { Err(format!("expected {s:?}")) } }
    fn plain(&mut self) -> Result<String, String> { match self.peek().cloned() { Some(T::Name(n)) => { self.i += 1; Ok(n) } _ => Err("expected a name".into()) } }
    fn name(&mut self) -> Result<String, String> { let n = self.plain()?; self.index(n) }
    /// `k[2][3]` is another spelling of the name `k_2_3`.
    fn index(&mut self, mut n: String) -> Result<String, String> {
        while self.eat("[") { let i = self.fixed(0)?; self.need("]")?; if !(0..=MAX_INDEX).contains(&i) { return Err(format!("index must be between 0 and {MAX_INDEX}: {n}[{i}]")); } n += &format!("_{i}"); }
        Ok(n)
    }
    /// A number known while reading the program: loop variables and + - *
    fn fixed(&mut self, deep: usize) -> Result<i64, String> {
        if deep > MAX_DEEP { return Err("expression nested too deeply".into()); }
        let far = || "number too large".to_string();
        let mut sum = 0i64;
        let mut minus = false;
        loop {
            let mut x = 1i64;
            loop {
                let y = if self.eat("(") { let y = self.fixed(deep + 1)?; self.need(")")?; y } else {
                    let Some(T::Num(n)) = self.peek().cloned() else { return Err("a constant number or a loop variable is needed here".into()) };
                    self.i += 1;
                    i64::try_from(n).map_err(|_| far())?
                };
                x = x.checked_mul(y).ok_or_else(far)?;
                if !self.eat("*") { break; }
            }
            sum = if minus { sum.checked_sub(x) } else { sum.checked_add(x) }.ok_or_else(far)?;
            minus = if self.eat("+") { false } else if self.eat("-") { true } else { return Ok(sum) };
        }
    }
    /// A complete expression. The depth produced by expanding `def` is bounded here: later steps walk the expression recursively.
    fn whole(&mut self) -> Result<E, String> { let e = self.expr(0, 0)?; if depth(&e) > 400 { return Err("expression nested too deeply".into()); } Ok(e) }
    fn open(&mut self, f: &str, a: Vec<E>) -> Result<E, String> {
        let (names, body) = &self.defs[f];
        if a.len() != names.len() { return Err(format!("{f}: wrong number of values")); }
        let v: HashMap<_, _> = names.iter().zip(&a).collect();
        // weighed first: nested calls can build an expression far larger than the text
        let w = weigh(body, &|n| names.iter().position(|x| x == n).map_or(1, |i| weigh(&a[i], &|_| 1)));
        *self.left = self.left.checked_sub(w).ok_or("program too long")?;
        let e = fill(body, &v);
        if depth(&e) > 400 { return Err("expression nested too deeply".into()); }
        Ok(e)
    }
    fn node(&mut self) -> Result<(), String> { *self.left = self.left.checked_sub(1).ok_or("program too long")?; Ok(()) }
    fn op(&mut self, k: &'static str, a: E, b: E) -> Result<E, String> { self.node()?; Ok(E::Op(k, Box::new(a), Box::new(b))) }
    /// 0 or, 1 and, 2 not, 3 comparison, 4 addition, 5 multiplication, 6 unary
    fn expr(&mut self, lv: u8, deep: usize) -> Result<E, String> {
        if deep > MAX_DEEP { return Err("expression nested too deeply".into()); }
        let ops: &[&'static str] = match lv { 0 => &["or"], 1 => &["and"], 3 => &["==", "!=", "<=", ">=", "<", ">"], 4 => &["+", "-"], 5 => &["*"], _ => &[] };
        if lv == 2 { return if self.eat("not") { let x = self.expr(2, deep + 1)?; self.op("not", x, E::Num(Fr::zero())) } else { self.expr(3, deep) }; }
        if lv == 6 { return self.unit(deep + 1); }
        let mut a = self.expr(lv + 1, deep)?;
        while let Some(k) = ops.iter().find(|k| self.eat(k)) {
            let b = self.expr(lv + 1, deep)?;
            a = self.op(k, a, b)?;
            if lv == 3 { break; } // a < b < c cannot be written
        }
        Ok(a)
    }
    fn unit(&mut self, deep: usize) -> Result<E, String> {
        self.node()?;
        if self.eat("-") { let x = self.expr(6, deep)?; return self.op("-", E::Num(Fr::zero()), x); }
        if self.eat("(") { let e = self.expr(0, deep)?; self.need(")")?; return Ok(e); }
        let t = self.peek().cloned().ok_or("unfinished expression")?;
        self.i += 1;
        match t {
            T::Num(n) => Ok(E::Num(n.into())),
            T::Text(s) => Ok(E::Num(zk::to_field(s.as_bytes()))),
            T::Name(n) if self.eat("(") => {
                let mut a = vec![];
                loop { a.push(self.expr(0, deep)?); if !self.eat(",") { break; } }
                self.need(")")?;
                let ok = match &n[..] { "if" => a.len() == 3, "id" => a.len() == 1, "div" | "mod" | "min" | "max" => a.len() == 2, "hash" => a.len() <= 16, "card" => (2..=9).contains(&a.len()), _ if self.defs.contains_key(&n) => return self.open(&n, a), "pick" => a.len() == 2 || a.len() == 3, "sum" => a.len() == 1, _ => return Err(format!("no such function: {n}")) };
                if ok { Ok(E::Call(n, a)) } else { Err(format!("{n}: wrong number of values")) }
            }
            T::Name(n) if !WORDS.contains(&&n[..]) => Ok(E::Name(self.index(n)?)),
            _ => Err("expected an expression".into()),
        }
    }
}
const WORDS: [&str; 21] = ["unbanned", "and", "or", "not", "if", "id", "hash", "card", "secret", "input", "public", "list", "let", "member", "assert", "output", "mark", "tally", "give", "take", "send"];

/// The array of `pick` and `sum`: complete rows starting at 1. `k_1_1 ..` if `dims` = 2, otherwise a single row `k_1 ..`
fn cells(e: &E, dims: usize, has: impl Fn(&str) -> bool) -> Result<Vec<Vec<String>>, String> {
    let E::Name(k) = e else { return Err("pick and sum take the name of an array".into()) };
    let none = || format!("{k}: no such array with {dims} dimensions");
    let run = |p: &str| (1..=MAX_PICK + 1).map(|i| format!("{p}_{i}")).take_while(|n| has(n)).collect::<Vec<_>>();
    let rows = if dims == 1 { vec![run(k)] } else { (1..=MAX_PICK + 1).map(|i| run(&format!("{k}_{i}"))).take_while(|r| !r.is_empty()).collect() };
    if rows.is_empty() || rows[0].is_empty() || rows.iter().any(|r| r.len() != rows[0].len()) { return Err(none()); }
    if rows.len() * rows[0].len() > MAX_PICK { return Err(format!("{k}: pick and sum work on arrays of at most {MAX_PICK} elements")); }
    Ok(rows)
}
/// (is it a condition, is it derived from `me`)
type Kind = (bool, bool);
fn kind(e: &E, env: &HashMap<String, Kind>) -> Result<Kind, String> {
    let want = |x: &E, b: bool| -> Result<bool, String> { let (k, me) = kind(x, env)?; if k == b { Ok(me) } else if b { Err("a condition is needed here, got a number".into()) } else { Err("a number is needed here, got a condition".into()) } };
    Ok(match e {
        E::Num(_) => (false, false),
        E::Name(n) => *env.get(n).ok_or(format!("undefined name: {n}"))?,
        E::Op("not", a, _) => (true, want(a, true)?),
        E::Op(k, a, b) => { let c = matches!(*k, "and" | "or"); (c || !matches!(*k, "+" | "-" | "*"), want(a, c)? | want(b, c)?) }
        E::Call(f, a) if f == "pick" || f == "sum" => {
            let mut me = false;
            for x in &a[1..] { me |= want(x, false)?; }
            // which element is picked is unknown: if any is derived from `me`, so is the result
            for n in cells(&a[0], a.len().max(2) - 1, |n| env.contains_key(n))?.into_iter().flatten() { me |= want(&E::Name(n), false)?; }
            (false, me)
        }
        E::Call(f, a) => { let mut me = false; for (i, x) in a.iter().enumerate() { me |= want(x, f == "if" && i == 0)?; } (false, me) }
    })
}
impl Lang {
    pub fn parse(src: &str) -> Result<Lang, String> {
        if src.len() > MAX_SRC { return Err("program too long".into()); }
        let mut l = Lang { text: String::new(), secrets: vec![], inputs: vec![], publics: vec![], outputs: vec![], list: false, unbanned: false, marks: 0, turns: 0, members: 0, tally: None, gives: vec![], takes: vec![], lines: vec![], told: vec![], arrays: HashMap::new(), wide: false, defs: HashMap::new(), body: vec![], from: vec![] };
        let (mut env, mut left) = (HashMap::from([("me".to_string(), (false, true))]), MAX_NODES);
        for (no, raw) in src.lines().enumerate() {
            l.line(raw, &mut env, &mut left).map_err(|e| format!("line {}: {e}", no + 1))?;
        }
        if l.body.is_empty() { return Err("the program asks for nothing".into()); }
        let rest = 3 + l.unbanned as usize + l.outputs.len() + l.tail();
        l.wide = l.publics.len() > 1 && rest + l.publics.len() > run::MAX_DATA;
        if l.marks > run::MAX_NUL || rest + l.width() > run::MAX_DATA || l.publics.len() > MAX_PUBLIC { return Err("too many public values".into()); }
        if l.members + l.takes.len() > 4 || l.gives.len() > 4 { return Err("at most 4 member/take and 4 give/send".into()); }
        // otherwise a banned person could pass by writing another number instead of `me`
        if l.unbanned && (l.members == 0 || !l.body.iter().any(|s| matches!(s, S::Member(E::Call(f, a)) if f == "card" && matches!(&a[0], E::Call(g, b) if g == "id" && matches!(&b[0], E::Name(n) if n == "me"))))) { return Err("unbanned needs `member card(id(me), ..)`".into()); }
        // a sealed count also includes half-approved votes; the note could then count in two jobs at once
        if !l.takes.is_empty() && l.tally.is_some() { return Err("take and tally cannot be used in the same program".into()); }
        if !l.takes.is_empty() { if l.list { return Err("list and take cannot be used in the same program".into()); } l.list = true; } // its root is the list of notes
        l.text = l.lines.join("\n");
        Ok(l)
    }
    fn line(&mut self, raw: &str, env: &mut HashMap<String, Kind>, left: &mut usize) -> Result<(), String> {
        let raw = raw.trim().replace('\t', " ");
        if raw.chars().any(char::is_control) { return Err("invisible character".into()); }
        let t = tokens(&raw)?;
        if t.is_empty() { return Ok(()); }
        // drop the comment, keep the spaces; a # inside quotes is not a comment
        let (mut q, mut end) = (None, raw.len());
        for (i, c) in raw.char_indices() { match q { None if c == '#' => { end = i; break; } None if c == '\'' || c == '"' => q = Some(c), Some(k) if k == c => q = None, _ => {} } }
        let raw = raw[..end].trim().to_string();
        let outs = self.outputs.len();
        self.step(&t, &raw, &mut vec![], env, left)?;
        // an `output` inside a loop shows on the consent screen too
        for n in &self.outputs[outs..] { self.told.push(raw.strip_prefix("output ").map_or_else(|| format!("{n}, from the line: {raw}"), String::from)); }
        self.lines.push(raw);
        Ok(())
    }
    /// `for i in 1..9, j in i+1..9: command`. The loop variable is replaced by its number in the rest of the line.
    fn each(&mut self, t: &[T], raw: &str, at: &mut Vec<String>, env: &mut HashMap<String, Kind>, left: &mut usize) -> Result<(), String> {
        let none = Defs::new();
        let mut p = Parser { t, i: 0, left, defs: &none };
        let n = p.plain()?;
        if WORDS.contains(&&n[..]) || env.contains_key(&n) { return Err(format!("this name is in use: {n}")); }
        if p.plain().ok().as_deref() != Some("in") { return Err("a loop is written like this: for i in 1..9: command".into()); }
        let a = p.fixed(0)?;
        p.need("..")?;
        let b = p.fixed(0)?;
        if a < 0 || b > MAX_INDEX { return Err(format!("a loop must be between 0 and {MAX_INDEX}: {a}..{b}")); }
        let more = p.eat(",");
        if !more { p.need(":")?; }
        let rest = &t[p.i..];
        for v in a..=b {
            *left = left.checked_sub(1).ok_or("program too long")?;
            let u: Vec<T> = rest.iter().map(|x| if matches!(x, T::Name(k) if *k == n) { T::Num(v as u64) } else { x.clone() }).collect();
            at.push(format!("{n}={v}"));
            if more { self.each(&u, raw, at, env, left)?; } else {
                if matches!(u.first(), Some(T::Name(w)) if ["secret", "public", "input", "list", "def"].contains(&&w[..])) { return Err("nothing can be defined in a loop; an array is defined like this: input k[9]".into()); }
                self.step(&u, raw, at, env, left)?;
            }
            at.pop();
        }
        Ok(())
    }
    fn step(&mut self, t: &[T], raw: &str, at: &mut Vec<String>, env: &mut HashMap<String, Kind>, left: &mut usize) -> Result<(), String> {
        let had = self.body.len();
        let Some(T::Name(word)) = t.first() else { return Err("a line must start with a command".into()) };
        if word == "for" {
            self.each(&t[1..], raw, at, env, left)?;
            // a loop that never runs would silently remove a condition the author believes is there
            return if at.is_empty() && self.body.len() == had { Err("the loop never runs".into()) } else { Ok(()) };
        }
        let defs = std::mem::take(&mut self.defs);
        let e = self.command(word, t, env, left, &defs);
        self.defs = defs;
        if let Some((n, d)) = e? { self.defs.insert(n, d); }
        while self.from.len() < self.body.len() { self.from.push(if at.is_empty() { raw.into() } else { format!("{raw} ({})", at.join(", ")) }); }
        Ok(())
    }
    /// A single command; for `def` returns the new function.
    fn command(&mut self, word: &str, t: &[T], env: &mut HashMap<String, Kind>, left: &mut usize, defs: &Defs) -> Result<Option<(String, (Vec<String>, E))>, String> {
        let mut p = Parser { t, i: 1, left, defs };
        let mut new = None;
        let fresh = |n: String, k: Kind, env: &mut HashMap<String, Kind>| -> Result<String, String> {
            if WORDS.contains(&&n[..]) || env.insert(n.clone(), k).is_some() { return Err(format!("this name is in use: {n}")); }
            Ok(n)
        };
        match word {
            "secret" => { let n = fresh(p.plain()?, (false, false), env)?; self.secrets.push(n) }
            // `public p[4][4]`: p_1_1 .. p_4_4
            "public" | "input" => {
                let n = p.plain()?;
                let mut all = vec![vec![]];
                while p.eat("[") {
                    let k = p.fixed(0)?;
                    p.need("]")?;
                    if !(1..=MAX_INDEX).contains(&k) || all.len() * k as usize > MAX_INDEX as usize { return Err(format!("an array can have at most {MAX_INDEX} values")); }
                    all = all.iter().flat_map(|a: &Vec<i64>| (1..=k).map(move |i| [&a[..], &[i]].concat())).collect();
                }
                let q = match p.peek().cloned() { Some(T::Text(q)) if word == "input" => { p.i += 1; q } _ => n.clone() };
                for a in all {
                    p.node()?;
                    let one = fresh(a.iter().fold(n.clone(), |n, i| format!("{n}_{i}")), (false, false), env)?;
                    if !a.is_empty() { self.arrays.entry(n.clone()).or_insert_with(|| (q.clone(), vec![])).1.push(one.clone()); }
                    if word == "public" { self.publics.push(one); continue; }
                    let q = if a.is_empty() { q.clone() } else { format!("{q} ({})", a.iter().map(|i| i.to_string()).collect::<Vec<_>>().join(", ")) };
                    self.inputs.push((one, q));
                }
            }
            "def" => {
                let n = p.plain()?;
                if WORDS.contains(&&n[..]) || ["div", "mod", "min", "max"].contains(&&n[..]) || defs.contains_key(&n) { return Err(format!("this name is in use: {n}")); }
                p.need("(")?;
                let mut v = vec![];
                loop { let k = p.plain()?; if WORDS.contains(&&k[..]) || k == "me" || v.contains(&k) { return Err(format!("this name is in use: {k}")); } v.push(k); if !p.eat(",") { break; } }
                p.need(")")?;
                p.need("=")?;
                let e = p.whole()?;
                let bad = std::cell::RefCell::new(None);
                weigh(&e, &|x| { if !v.iter().any(|k| k == x) { *bad.borrow_mut() = Some(x.to_string()); } 1 });
                // silently using a name from outside would mean the function does not work the way it reads
                if let Some(x) = bad.into_inner() { return Err(format!("a function uses only its own values: {x}")); }
                new = Some((n, (v, e)));
            }
            "list" => { p.name()?; if std::mem::replace(&mut self.list, true) { return Err("at most one list".into()); } }
            "let" | "output" => {
                let n = p.name()?;
                let e = if word == "output" && p.peek().is_none() { E::Name(n.clone()) } else { p.need("=")?; p.whole()? }; // `output x` means `output x = x`
                let k = kind(&e, env)?;
                if word == "let" { self.body.push(S::Let(fresh(n, k, env)?, e)); } else {
                    if k.0 { return Err("output must be a number; you can write if(condition, 1, 0)".into()); }
                    if k.1 { return Err("a value derived from me cannot be an output".into()); }
                    if WORDS.contains(&&n[..]) || self.outputs.contains(&n) { return Err(format!("this name is in use: {n}")); }
                    self.outputs.push(n);
                    self.body.push(S::Output(e));
                }
            }
            "give" | "send" => {
                let send = word == "send";
                let mut v = vec![];
                loop {
                    let e = p.whole()?;
                    let k = kind(&e, env)?;
                    if k.0 { return Err(format!("{word} needs a number")); }
                    // the receiving program can `output` the value
                    if k.1 { return Err(format!("a value derived from me cannot be a {word}")); }
                    v.push(e);
                    if !p.eat(",") { break; }
                }
                if v.len() > MAX_VALS { return Err(format!("a note holds at most {MAX_VALS} values")); }
                self.gives.push(send);
                self.body.push(if send { S::Send(v) } else { S::Give(v) });
            }
            "take" => {
                let mut v = vec![];
                loop { v.push(fresh(p.name()?, (false, false), env)?); if !p.eat(",") { break; } }
                if v.len() > MAX_VALS { return Err(format!("a note holds at most {MAX_VALS} values")); }
                self.takes.push(v.len());
                self.marks += 1;
                self.body.push(S::Take(v));
            }
            "tally" => {
                let n = p.name()?;
                let k = env.get(&n).ok_or(format!("undefined name: {n}"))?;
                if k.0 { return Err("tally needs a number".into()); }
                if k.1 { return Err("a value derived from me cannot be tallied".into()); }
                let Some(T::Num(k @ 2..=8)) = p.peek().cloned() else { return Err("the number of options must be 2-8: tally choice 3".into()) };
                p.i += 1;
                if self.tally.replace((n.clone(), k as usize)).is_some() { return Err("at most one tally".into()); }
                self.body.push(S::Tally(n));
            }
            "unbanned" => { if std::mem::replace(&mut self.unbanned, true) { return Err("at most one unbanned".into()); } self.body.push(S::Unbanned); }
            "assert" | "member" | "mark" => {
                let e = p.whole()?;
                let k = kind(&e, env)?.0;
                let e = if word == "mark" && p.peek() == Some(&T::Name("times".into())) {
                    let Some(T::Num(n @ 2..=MAX_TIMES)) = t.get(p.i + 1).cloned() else { return Err(format!("times needs a number from 2 to {MAX_TIMES}: mark me times 3")) };
                    p.i += 2;
                    if k { return Err("a number is needed here".into()); }
                    if std::mem::replace(&mut self.turns, n) > 0 { return Err("at most one times".into()); }
                    let (turn, num) = (|| Box::new(E::Name(TURN.into())), |n: u64| Box::new(E::Num(n.into())));
                    self.body.push(S::Assert(E::Op("and", Box::new(E::Op(">=", turn(), num(1))), Box::new(E::Op("<=", turn(), num(n))))));
                    E::Call("hash".into(), vec![e, *turn()])
                } else { e };
                if k != (word == "assert") { return Err(if k { "a number is needed here" } else { "assert needs a condition" }.into()); }
                self.body.push(match word {
                    "assert" => S::Assert(e),
                    "member" => { if !self.list { return Err("write list first".into()); } self.members += 1; S::Member(e) }
                    _ => { self.marks += 1; S::Mark(e) }
                });
            }
            _ => return Err(format!("unknown command: {word}")),
        }
        if p.i < t.len() { return Err("could not understand the end of the line".into()); }
        Ok(new)
    }
    /// If the compiler ever produces a different circuit from the same text, `zk1` must change; otherwise stored keys would belong to the old circuit.
    pub fn id(&self) -> String { hex_sha(&format!("zk1|{}", self.text)) }
    /// Number of public values of the `tally`; they come last among the public inputs.
    pub fn sealed(&self) -> usize { self.tally.as_ref().map_or(0, |t| seal::width(t.1)) }
    /// Number of public values of the `take`s: last week and note keys
    pub fn once(&self) -> usize { if self.takes.is_empty() { 0 } else { 1 + 2 * self.takes.len() } }
    /// Public values after the `output`s: the notes, then the seal
    pub fn tail(&self) -> usize { self.gives.len() + self.sealed() }
    /// Number of notes sent to someone else
    pub fn sends(&self) -> usize { self.gives.iter().filter(|s| **s).count() }
    /// Is the first mark `mark me`? Only visits to such a page can be banned.
    pub fn bannable(&self) -> bool { self.takes.is_empty() && matches!(self.body.iter().find(|s| matches!(s, S::Mark(_))), Some(S::Mark(E::Name(n))) if n == "me") }
    /// Space the program's public values take in the proof
    fn width(&self) -> usize { if self.wide { 1 } else { self.publics.len() } }
    /// Names, counting an array as one: (name, for an array its question and number of elements)
    pub fn grouped<'a>(&'a self, names: impl Iterator<Item = &'a String>) -> Vec<(&'a str, Option<(&'a str, usize)>)> {
        let (first, mut skip) = (self.arrays.iter().map(|(k, (q, v))| (&v[0], (&k[..], &q[..], v.len()))).collect::<HashMap<_, _>>(), 0);
        let mut o = vec![];
        for n in names {
            if skip > 0 { skip -= 1; continue; }
            match first.get(n) { Some((k, q, len)) => { skip = len - 1; o.push((*k, Some((*q, *len)))); } None => o.push((&n[..], None)) }
        }
        o
    }
    /// Public values for the consent screen; an array is a single line.
    pub fn shown<V: std::fmt::Display>(&self, public: &[V]) -> Vec<String> {
        let mut v = public.iter();
        self.grouped(self.publics.iter()).into_iter().map(|(k, a)| format!("{k} = {}", v.by_ref().take(a.map_or(1, |a| a.1)).map(|x| x.to_string()).collect::<Vec<_>>().join(", "))).collect()
    }
    /// Distributes arrays given together as `p=1,2,3` (`p#0`, `p#1`, ..) to their separate names.
    pub fn spread<V: Clone>(&self, given: &HashMap<String, V>) -> Result<HashMap<String, V>, String> {
        // an array with one element is given as `p=5`
        let mut out: HashMap<String, V> = HashMap::new();
        for (k, v) in given.iter().filter(|(k, _)| !k.contains('#')) {
            let k = match self.arrays.get(k) { Some((_, n)) if n.len() == 1 => &n[0], Some((_, n)) => return Err(format!("{k}: {} values needed, 1 given", n.len())), None => k };
            if out.insert(k.clone(), v.clone()).is_some() { return Err(format!("the same value was given twice: {k}")); }
        }
        for (k, _) in given.iter().filter(|(k, _)| k.ends_with("#0")) {
            let base = &k[..k.len() - 2];
            let (_, names) = self.arrays.get(base).ok_or(format!("the program has no such array: {base}"))?;
            let n = (0..).take_while(|i| given.contains_key(&format!("{base}#{i}"))).count();
            if n != names.len() { return Err(format!("{base}: {} values needed, {n} given", names.len())); }
            for (i, x) in names.iter().enumerate() { if out.insert(x.clone(), given[&format!("{base}#{i}")].clone()).is_some() { return Err(format!("the same value was given twice: {x}")); } }
        }
        Ok(out)
    }
    /// Values sent in the clear, in the order of `outputs`: shown on the consent screen as "sent in the clear".
    pub fn told(&self) -> Vec<&str> { self.told.iter().map(|l| &l[..]).collect() }
}
fn hex_sha(s: &str) -> String { use sha2::Digest; crate::wire::hex(&sha2::Sha256::digest(s)) }

/// Most values in a note
pub const MAX_VALS: usize = 4;
/// A note is valid for this many weeks after the job that gave it closes; the relay keeps its spent mark until then.
pub const NOTE_LIFE: u64 = 52;
/// A private note. Its leaf is `H(owner, last week, values)` and its owner is `H(me, blind)`: without `me` the note cannot be used, without `blind` its value cannot be found by trial.
#[derive(Clone, Debug, PartialEq)]
pub struct Note { pub blind: Fr, /** last week */ pub exp: u64, pub vals: Vec<Fr> }
impl Note {
    pub fn leaf(&self, me: Fr) -> Fr { leaf(address(me, self.blind), self.exp, &self.vals) }
    /// The note's spending secret; its public key is visible in jobs.
    pub fn key(&self, me: Fr) -> Fr { h(1303, &[me, self.leaf(me)]) }
    pub fn text(&self) -> String { format!("{} {} {}", crate::wire::fr(self.blind), self.exp, crate::wire::frs(&self.vals)) }
    pub fn parse(s: &str) -> Option<Note> {
        let [b, e, v] = s.split(' ').collect::<Vec<_>>()[..] else { return None };
        let vals = v.split(',').map(crate::wire::unfr).collect::<Option<Vec<_>>>()?;
        Some(Note { blind: crate::wire::unfr(b)?, exp: e.parse().ok()?, vals })
    }
}
fn leaf(to: Fr, exp: u64, vals: &[Fr]) -> Fr { h(1320 + vals.len() as u64, &[&[to, exp.into()], vals].concat()) }
/// Address for receiving a note. Made with a fresh `blind` for each note; it does not show `me`, and two addresses of one person cannot be linked.
pub fn address(me: Fr, blind: Fr) -> Fr { h(1301, &[me, blind]) }
fn check_sum(a: &str) -> String { hex_sha(&format!("zkp-address|{a}"))[..8].into() }
/// A note sent to a mistyped address does not come back; so the address carries a checksum.
pub fn address_text(a: Fr) -> String { let a = crate::wire::fr(a); format!("note1{a}{}", check_sum(&a)) }
pub fn address_parse(s: &str) -> Option<Fr> { let (a, c) = s.strip_prefix("note1")?.split_at_checked(64)?; if c == check_sum(a) { crate::wire::unfr(a) } else { None } }
/// The receiver's half of a sent note. The other half (`blind` and `me`) is only with the receiver: the sender can neither spend the note nor see it spent.
#[derive(Clone, Debug, PartialEq)]
pub struct Sent { pub to: Fr, /** last week */ pub exp: u64, pub vals: Vec<Fr> }
impl Sent {
    pub fn leaf(&self) -> Fr { leaf(self.to, self.exp, &self.vals) }
    pub fn text(&self) -> String { format!("{} {} {}", address_text(self.to), self.exp, crate::wire::frs(&self.vals)) }
    pub fn parse(s: &str) -> Option<Sent> {
        let (a, rest) = s.split_once(' ')?;
        let n = Note::parse(&format!("{} {rest}", crate::wire::fr(Fr::zero())))?;
        Some(Sent { to: address_parse(a)?, exp: n.exp, vals: n.vals })
    }
}
/// Limits of the ban list: how many separate scopes (page, day) and how many marks. The sizes are fixed so the circuit does not change with the list.
pub const BAN_SCOPES: usize = 8;
pub const BAN_MARKS: usize = 64;
/// Banned visits. The client computes the scopes itself; the marks are the values of `mark me` (the first mark) in those scopes.
#[derive(Clone, Debug, PartialEq)]
pub struct Bans { scopes: Vec<Fr>, marks: Vec<Fr> }
impl Bans {
    /// Empty places get scope 0 and mark 1: in scope 0 the mark is always 0, never 1.
    pub fn new(list: &[(Fr, Fr)]) -> Option<Bans> {
        let (mut scopes, mut marks): (Vec<Fr>, Vec<Fr>) = (vec![], vec![]);
        for (s, m) in list {
            if s.is_zero() || m.is_zero() { return None; }
            if !scopes.contains(s) { scopes.push(*s); }
            if !marks.contains(m) { marks.push(*m); }
        }
        if scopes.len() > BAN_SCOPES || marks.len() > BAN_MARKS { return None; }
        scopes.resize(BAN_SCOPES, Fr::zero());
        marks.resize(BAN_MARKS, Fr::from(1u64));
        Some(Bans { scopes, marks })
    }
    fn all(&self) -> Vec<Fr> { [&self.scopes[..], &self.marks].concat() }
    /// Public input; if the program contains `unbanned` it is the last of the `public` values.
    pub fn digest(&self) -> Fr { h(1201, &self.all()) }
    pub fn holds(&self, me: Fr) -> bool { self.scopes.iter().any(|s| self.marks.contains(&mark(me, *s, 0))) }
}
/// All inputs of a program. `marks` and `outs` are computed (`solve`).
#[derive(Clone)]
pub struct Inputs { pub bans: Bans, pub until: u64, pub scope: Fr, pub ask: Fr, /** the secrets and what the user typed; including `me` */ pub secret: HashMap<String, Fr>, pub public: Vec<Fr>, pub root: Fr, pub paths: Vec<Path>, pub marks: Vec<Fr>, /** the `output`s, then the sealed choice if any */ pub outs: Vec<Fr>, pub keys: Vec<Pt>, /** randomness of the seal; without it `solve` does not make the seal */ pub r: Option<Sc>, /** blindings of the `give`s; computed by `solve` */ pub blinds: Vec<Fr>, /** receiver addresses of the `send`s */ pub to: Vec<Fr>, /** notes of the `take`s */ pub notes: Vec<Note>, /** `[last week, note keys..]`; computed by `solve` */ pub once: Vec<Fr> }
#[derive(Clone)]
pub struct Circuit { pub l: Lang, pub x: Inputs }
#[derive(Default)]
struct Seen { marks: Vec<Fr>, outs: Vec<Fr>, gives: Vec<Note>, sent: Vec<Sent>, /** leaves of the notes, in line order */ given: Vec<Fr>, once: Vec<Fr>, sealed: Vec<Fr>, leaves: Vec<Fr>, /** number of constraints at the end of each line */ ends: Vec<usize> }

fn bits(cs: &ConstraintSystemRef<Fr>, v: &V, n: usize) -> Res<Vec<Boolean<Fr>>> {
    let b: Vec<_> = (0..n).map(|i| Boolean::new_witness(cs.clone(), || Ok(v.value()?.into_bigint().get_bit(i)))).collect::<Res<_>>()?;
    let mut sum = V::zero();
    for (i, x) in b.iter().enumerate() { sum += V::from(x.clone()) * Fr::from(1u128 << i); }
    sum.enforce_equal(v)?;
    Ok(b)
}
fn le(cs: &ConstraintSystemRef<Fr>, a: &V, b: &V) -> Res<V> {
    bits(cs, a, 64)?;
    bits(cs, b, 64)?;
    Ok(V::from(bits(cs, &(b - a + Fr::from(1u128 << 64)), 65)?[64].clone())) // top bit of b - a + 2^64
}
/// (quotient, remainder). a, b and the quotient are kept below 2^64: q*b + r does not wrap in the field, so there is a single (q, r).
fn divide(cs: &ConstraintSystemRef<Fr>, a: &V, b: &V) -> Res<(V, V)> {
    let n = |v: &V| -> u128 { let l = v.value().unwrap_or_default().into_bigint().0; l[0] as u128 | (l[1] as u128) << 64 };
    let (x, y) = (n(a), n(b));
    divided(cs, a, b, x.checked_div(y).unwrap_or(0).into(), x.checked_rem(y).unwrap_or(0).into())
}
fn divided(cs: &ConstraintSystemRef<Fr>, a: &V, b: &V, q: Fr, r: Fr) -> Res<(V, V)> {
    let (q, r) = (wit(cs, q)?, wit(cs, r)?);
    bits(cs, a, 64)?;
    bits(cs, &q, 64)?;
    le(cs, b, &r)?.enforce_equal(&V::zero())?; // r < b; b = 0 is ruled out here
    (&q * b + &r).enforce_equal(a)?;
    Ok((q, r))
}
fn not(x: V) -> V { V::one() - x }
/// `n` bits: the one at `at` is 1, the others 0. Cannot be satisfied if `at` is outside 1..n.
fn one_hot(cs: &ConstraintSystemRef<Fr>, at: &V, n: usize) -> Res<Vec<V>> { hot(cs, at, at.value().ok(), n) }
/// `is`: the index the prover uses to fill the bits; if honest, the value of `at`.
fn hot(cs: &ConstraintSystemRef<Fr>, at: &V, is: Option<Fr>, n: usize) -> Res<Vec<V>> {
    let (mut all, mut out) = (V::zero(), vec![]);
    for i in 1..=n as u64 {
        let b = wit(cs, ((is == Some(i.into())) as u64).into())?;
        // a bit whose index does not match must be 0; since the sum is 1, the matching one is 1
        b.mul_equals(&(at - Fr::from(i)), &V::zero())?;
        all += &b;
        out.push(b);
    }
    all.enforce_equal(&V::one())?;
    Ok(out)
}
fn ev(cs: &ConstraintSystemRef<Fr>, e: &E, env: &HashMap<String, V>) -> Res<V> {
    if cs.num_constraints() > MAX_SIZE { return Err(SynthesisError::PolynomialDegreeTooLarge); } // a single row can be large too
    Ok(match e {
        E::Num(n) => V::constant(*n),
        E::Name(n) => env.get(n).cloned().ok_or(SynthesisError::AssignmentMissing)?,
        E::Op(k, a, b) => {
            let (a, b) = (ev(cs, a, env)?, ev(cs, b, env)?);
            match *k {
                "+" => a + b, "-" => a - b, "*" | "and" => a * b, "or" => &a + &b - &a * &b, "not" => not(a),
                "==" => V::from(a.is_eq(&b)?), "!=" => not(V::from(a.is_eq(&b)?)),
                "<=" => le(cs, &a, &b)?, ">=" => le(cs, &b, &a)?, "<" => not(le(cs, &b, &a)?), _ => not(le(cs, &a, &b)?),
            }
        }
        E::Call(f, a) if f == "pick" || f == "sum" => {
            let rows = cells(&a[0], a.len().max(2) - 1, |n| env.contains_key(n)).map_err(|_| SynthesisError::AssignmentMissing)?;
            if f == "sum" { return Ok(rows[0].iter().fold(V::zero(), |s, n| s + &env[n])); }
            let at = a[1..].iter().map(|x| ev(cs, x, env)).collect::<Res<Vec<_>>>()?;
            let col = one_hot(cs, at.last().unwrap(), rows[0].len())?;
            let row = if at.len() == 2 { one_hot(cs, &at[0], rows.len())? } else { vec![V::one()] };
            let mut out = V::zero();
            for (j, c) in col.iter().enumerate() { out += c * row.iter().zip(&rows).fold(V::zero(), |s, (b, r)| s + b * &env[&r[j]]); }
            out
        }
        E::Call(f, a) => {
            let a = a.iter().map(|x| ev(cs, x, env)).collect::<Res<Vec<_>>>()?;
            match &f[..] { "if" => &a[0] * (&a[1] - &a[2]) + &a[2], "id" => hv(cs, 1000, &a)?, "div" => divide(cs, &a[0], &a[1])?.0, "mod" => divide(cs, &a[0], &a[1])?.1,
                "min" | "max" => { let c = le(cs, &a[0], &a[1])?; let (x, y) = if f == "min" { (&a[0], &a[1]) } else { (&a[1], &a[0]) }; c * (x - y) + y }
                "card" => hv(cs, card_dom(a.len() - 1), &a)?, _ => hv(cs, 1100 + a.len() as u64, &a)? }
        }
    })
}
/// Index of the first unsatisfied constraint
fn broken(cs: &ConstraintSystemRef<Fr>) -> Result<Option<usize>, String> {
    cs.finalize();
    let (m, c) = (cs.to_matrices().ok_or("could not set up the program")?, cs.borrow().ok_or("could not set up the program")?);
    let dot = |r: &[(Fr, usize)]| r.iter().map(|(k, i)| *k * if *i < c.instance_assignment.len() { c.instance_assignment[*i] } else { c.witness_assignment[*i - c.instance_assignment.len()] }).sum::<Fr>();
    Ok((0..m.a.len()).find(|&i| dot(&m.a[i]) * dot(&m.b[i]) != dot(&m.c[i])))
}
pub fn mark(x: Fr, scope: Fr, i: usize) -> Fr { scope * h(1003, &[x, scope, Fr::from(i as u64)]) }
impl Circuit {
    /// Joint key for `tally`. The randomness is derived from the program, the scope and all secrets (`me` included); called after the inputs are filled in.
    pub fn seal_with(&mut self, g: &seal::Group) {
        let Some((_, k)) = self.l.tally else { return };
        (self.x.keys, self.x.r) = (g.keys(k), Some(seal::derive(&[self.l.id().as_bytes(), crate::wire::fr(self.x.scope).as_bytes(), self.all().as_bytes()])));
    }
    /// All secret inputs; randomness is derived from them so that resending the same answer gives the same result.
    fn all(&self) -> String {
        let mut all: Vec<_> = self.x.secret.iter().map(|(n, v)| format!("{n}={}", crate::wire::fr(*v))).collect();
        all.sort();
        all.extend(self.x.notes.iter().map(Note::text));
        all.extend(self.x.to.iter().map(|a| crate::wire::fr(*a)));
        all.join("|")
    }
    pub fn empty(l: Lang) -> Self {
        let z = Fr::zero();
        let (secret, m, o, p, k) = (l.secrets.iter().chain(l.inputs.iter().map(|x| &x.0)).cloned().chain(["me".into()]).map(|n| (n, z)).collect(), l.marks, l.outputs.len() + l.tail(), l.publics.len() + l.unbanned as usize, l.members + l.takes.len());
        let (blinds, notes) = (vec![z; l.gives.len() - l.sends()], l.takes.iter().map(|n| Note { blind: z, exp: 0, vals: vec![z; *n] }).collect());
        let (once, to) = (vec![z; l.once()], vec![z; l.sends()]);
        let keys = vec![Pt::generator(); l.tally.as_ref().map_or(0, |t| t.1)];
        let mut secret: HashMap<_, _> = secret;
        if l.turns > 0 { secret.insert(TURN.into(), Fr::from(1u64)); }
        Circuit { l, x: Inputs { bans: Bans::new(&[]).unwrap(), until: 0, scope: z, ask: z, secret, public: vec![z; p], root: z, paths: vec![Path::empty(); k], marks: vec![z; m], outs: vec![z; o], keys, r: None, blinds, to, notes, once } }
    }
    pub fn public(&self) -> Vec<Fr> { public(&self.l, self.x.until, &self.x.marks, &self.x.once, self.x.scope, self.x.ask, self.x.root, &self.x.public, &self.x.outs) }
    /// `dry`: computes and returns the marks and outputs instead of binding them; also finds which line is not satisfied.
    fn build(&self, cs: &ConstraintSystemRef<Fr>, given: &[Fr], mut dry: Option<&mut Seen>) -> Res<()> {
        let (l, x) = (&self.l, &self.x);
        let p: Vec<V> = given.iter().map(|v| inp(cs, *v)).collect::<Res<_>>()?;
        // A public input that is never used would not be bound to the proof and could be changed afterwards.
        for v in &p { let w = wit(cs, v.value().unwrap_or_default())?; w.enforce_equal(v)?; let _ = w.square()?; }
        let (marks, rest) = p[1..].split_at(l.marks);
        let (once, rest) = rest.split_at(l.once());
        let (scope, rest) = (&rest[0], &rest[2..]);
        let (root, rest) = if l.list { (Some(&rest[0]), &rest[1..]) } else { (None, rest) };
        let (publics, outs) = rest.split_at(l.width() + l.unbanned as usize);
        let named = if l.wide {
            let v = x.public.get(..l.publics.len()).ok_or(SynthesisError::AssignmentMissing)?.iter().map(|v| wit(cs, *v)).collect::<Res<Vec<_>>>()?;
            hv(cs, 1202, &v)?.enforce_equal(&publics[0])?;
            v
        } else { publics[..l.publics.len()].to_vec() };
        let mut env: HashMap<String, V> = l.publics.iter().cloned().zip(named).collect();
        for n in l.secrets.iter().chain(l.inputs.iter().map(|x| &x.0)).chain([&"me".to_string()]) { env.insert(n.clone(), wit(cs, *x.secret.get(n).ok_or(SynthesisError::AssignmentMissing)?)?); }
        if l.turns > 0 { env.insert(TURN.into(), wit(cs, *x.secret.get(TURN).ok_or(SynthesisError::AssignmentMissing)?)?); }
        let (mut mi, mut oi, mut li, mut gi, mut si, mut ti) = (0, 0, 0, 0, 0, 0);
        if x.blinds.len() + l.sends() != l.gives.len() || x.to.len() != l.sends() || x.notes.iter().map(|n| n.vals.len()).ne(l.takes.iter().copied()) { return Err(SynthesisError::AssignmentMissing); }
        let me = env["me"].clone();
        for s in &l.body {
            match s {
                S::Let(n, e) => { let v = ev(cs, e, &env)?; env.insert(n.clone(), v); }
                S::Assert(e) => ev(cs, e, &env)?.enforce_equal(&V::one())?,
                S::Member(e) => {
                    let leaf = ev(cs, e, &env)?;
                    if let Some(d) = &mut dry { d.leaves.push(leaf.value()?); }
                    leaf.enforce_not_equal(&V::zero())?; // empty and deleted places are 0
                    root_var(cs, &leaf, &x.paths[li])?.enforce_equal(root.unwrap())?;
                    li += 1;
                }
                S::Output(e) => { let v = ev(cs, e, &env)?; if let Some(d) = &mut dry { d.outs.push(v.value()?); } else { v.enforce_equal(&outs[oi])?; } oi += 1; }
                S::Give(e) | S::Send(e) => {
                    let send = matches!(s, S::Send(_));
                    // the sender knows only the address; in `give` the owner of the address must be `me`
                    let to = if send { wit(cs, x.to[si])? } else { hv(cs, 1301, &[me.clone(), wit(cs, x.blinds[gi])?])? };
                    let mut v = vec![to, &p[0] + Fr::from(NOTE_LIFE)];
                    for e in e { v.push(ev(cs, e, &env)?); }
                    let leaf = hv(cs, 1318 + v.len() as u64, &v)?;
                    if let Some(d) = &mut dry {
                        let (exp, vals) = (x.until + NOTE_LIFE, v[2..].iter().map(|v| v.value()).collect::<Res<_>>()?);
                        d.given.push(leaf.value()?);
                        if send { d.sent.push(Sent { to: x.to[si], exp, vals }); } else { d.gives.push(Note { blind: x.blinds[gi], exp, vals }); }
                    } else { leaf.enforce_equal(&outs[l.outputs.len() + gi + si])?; }
                    if send { si += 1; } else { gi += 1; }
                }
                S::Take(names) => {
                    let exp = if dry.is_some() { wit(cs, x.notes[ti].exp.into())? } else { once[0].clone() };
                    let mut v = vec![hv(cs, 1301, &[me.clone(), wit(cs, x.notes[ti].blind)?])?, exp.clone()];
                    for (n, a) in names.iter().zip(&x.notes[ti].vals) { let a = wit(cs, *a)?; env.insert(n.clone(), a.clone()); v.push(a); }
                    let leaf = hv(cs, 1318 + v.len() as u64, &v)?;
                    if let Some(d) = &mut dry { d.leaves.push(leaf.value()?); }
                    leaf.enforce_not_equal(&V::zero())?;
                    root_var(cs, &leaf, &x.paths[li])?.enforce_equal(root.unwrap())?;
                    let key = hv(cs, 1303, &[me.clone(), leaf])?;
                    // the mark is derived from the note and does not include the line's index: the same note cannot be used in two lines of one job
                    let m = scope * hv(cs, 1304, &[key.clone(), scope.clone()])?;
                    // the note key is the same in all jobs: relays mark it independently of the program
                    let k = seal::spend_var(cs, &key)?;
                    if let Some(d) = &mut dry { if ti == 0 { d.once.push(exp.value()?); } d.once.extend([k.0.value()?, k.1.value()?]); } else { k.0.enforce_equal(&once[1 + 2 * ti])?; k.1.enforce_equal(&once[2 + 2 * ti])?; }
                    if let Some(d) = &mut dry { d.marks.push(m.value()?); } else { m.enforce_equal(&marks[mi])?; }
                    li += 1; mi += 1; ti += 1;
                }
                S::Tally(n) => {
                    if x.keys.len() != l.tally.as_ref().map_or(0, |t| t.1) { return Err(SynthesisError::AssignmentMissing); }
                    let v = seal::seal_var(cs, &env[n], &x.keys, x.r.unwrap_or_default())?;
                    if let Some(d) = &mut dry { d.sealed = v.iter().map(|v| v.value()).collect::<Res<_>>()?; } else { for (v, o) in v.iter().zip(&outs[l.outputs.len() + l.gives.len()..]) { v.enforce_equal(o)?; } }
                }
                S::Unbanned => {
                    let b = x.bans.all().into_iter().map(|v| wit(cs, v)).collect::<Res<Vec<_>>>()?;
                    hv(cs, 1201, &b)?.enforce_equal(&publics[l.width()])?;
                    let (scopes, marks) = b.split_at(BAN_SCOPES);
                    // all the differences are multiplied: if any is 0 the product is 0
                    let mut all = V::one();
                    for s in scopes {
                        let mine = s * hv(cs, 1003, &[me.clone(), s.clone(), V::zero()])?;
                        for m in marks { all *= m - &mine; }
                    }
                    all.enforce_not_equal(&V::zero())?;
                }
                S::Mark(e) => {
                    let v = scope * hv(cs, 1003, &[ev(cs, e, &env)?, scope.clone(), V::constant(Fr::from(mi as u64))])?;
                    if let Some(d) = &mut dry { d.marks.push(v.value()?); } else { v.enforce_equal(&marks[mi])?; }
                    mi += 1;
                }
            }
            if cs.num_constraints() > MAX_SIZE { return Err(SynthesisError::PolynomialDegreeTooLarge); }
            if let Some(d) = &mut dry { d.ends.push(cs.num_constraints()); }
        }
        Ok(())
    }
    /// Builds the circuit with the given public values; this is how tests play a cheating client.
    pub fn constrain(&self, cs: ConstraintSystemRef<Fr>, public: &[Fr]) -> Res<()> { self.build(&cs, public, None) }
    fn dry(&self) -> Result<(Seen, ConstraintSystemRef<Fr>), String> {
        let (mut d, cs) = (Seen::default(), ConstraintSystem::new_ref());
        match self.build(&cs, &self.public(), Some(&mut d)) { Ok(()) => Ok((d, cs)), Err(SynthesisError::PolynomialDegreeTooLarge) => Err("program too large".into()), Err(e) => Err(format!("could not set up the program: {e}")) }
    }
    /// Fills in marks, outputs and list paths. If a condition fails it says which line; that stays with the user only.
    pub fn solve(mut self, leaves: &[Fr]) -> Result<Self, String> {
        if self.l.unbanned {
            if self.x.bans.holds(self.x.secret["me"]) { return Err("the site has banned one of your earlier visits".into()); }
            *self.x.public.last_mut().unwrap() = self.x.bans.digest();
        }
        if self.l.tally.is_some() && self.x.r.is_none() { return Err("the program seals the vote (tally), but no joint key was given".into()); }
        // the blinding keeps the other side from finding the value by trial; it is derived only from the owner's secrets
        let seed = self.all();
        for i in 0..self.x.blinds.len() { self.x.blinds[i] = h(1302, &[self.x.secret["me"], self.x.scope, Fr::from(i as u64), zk::to_field(format!("{}|{seed}", self.l.id()).as_bytes())]); }
        let (d, _) = self.dry()?;
        for (i, leaf) in d.leaves.iter().enumerate() {
            let at = leaves.iter().position(|l| l == leaf && !leaf.is_zero()).ok_or(if self.l.takes.is_empty() { "you are not on the issuer's list" } else { "these notes are not in the job's list" })?;
            if d.leaves[..i].contains(leaf) && !self.l.takes.is_empty() { return Err("the same note cannot be used twice".into()); }
            (self.x.root, self.x.paths[i]) = zk::tree(leaves, Some(at));
        }
        if self.l.list && d.leaves.is_empty() { self.x.root = zk::tree(leaves, None).0; }
        let (d, cs) = self.dry()?;
        if let Some(i) = broken(&cs)?.map(|k| d.ends.iter().position(|e| k < *e).unwrap_or(0)) { return Err(format!("you do not meet the condition: {}", self.l.from.get(i).map_or("", |l| l))); }
        (self.x.marks, self.x.outs) = (d.marks, [d.outs, d.given, d.sealed].concat());
        self.x.once = d.once;
        Ok(self)
    }
    /// Notes given by a `solve`d program. If not stored the value is lost; it can be recomputed with the same inputs.
    pub fn given(&self) -> Result<Vec<Note>, String> { Ok(self.dry()?.0.gives) }
    /// Notes sent to others, in the order of `to`
    pub fn sent(&self) -> Result<Vec<Sent>, String> { Ok(self.dry()?.0.sent) }
    /// Signatures of the owner of the `take`n notes on this result (`stmt`)
    pub fn own(&self, stmt: &str) -> String { let me = self.x.secret["me"]; self.x.notes.iter().map(|n| crate::wire::hex(&seal::own(n.key(me), stmt))).collect::<Vec<_>>().join(",") }
    /// Tries a program before putting it on a site or a network. The identity is random; the list of the `member` lines and the notes of the `take` lines are made up
    /// from the given values. So it answers "what if these values were in the list". Nobody is banned; a vote is sealed with a temporary key.
    pub fn trial(l: Lang, mut given: HashMap<String, Fr>) -> Result<Circuit, String> {
        use ark_ff::UniformRand;
        let mut c = Circuit::empty(l);
        let rnd = || Fr::rand(&mut rand::rngs::OsRng);
        let mut need = |n: &str| given.remove(n).ok_or(format!("missing value: {n}"));
        for (n, p) in c.l.publics.iter().zip(&mut c.x.public) { *p = need(n)?; }
        for n in c.l.secrets.iter().chain(c.l.inputs.iter().map(|x| &x.0)) { c.x.secret.insert(n.clone(), need(n)?); }
        let takes = c.l.body.iter().filter_map(|s| if let S::Take(v) = s { Some(v) } else { None });
        for (v, n) in takes.zip(&mut c.x.notes) { *n = Note { blind: rnd(), exp: NOTE_LIFE, vals: v.iter().map(|n| need(n)).collect::<Result<_, _>>()? }; }
        if let Some(n) = given.keys().next() { return Err(format!("the program has no such name: {n}")); }
        c.x.secret.insert("me".into(), rnd());
        c.x.to = c.x.to.iter().map(|_| rnd()).collect();
        (c.x.scope, c.x.r) = (rnd(), Some(seal::random()));
        let leaves = c.dry()?.0.leaves;
        c.solve(&leaves)
    }
    /// (number of constraints) Help for the author of the program.
    pub fn size(&self) -> Result<usize, String> { let cs = ConstraintSystem::new_ref(); self.build(&cs, &self.public(), Some(&mut Seen::default())).map_err(|e| e.to_string())?; Ok(cs.num_constraints()) }
}
impl ConstraintSynthesizer<Fr> for Circuit {
    fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Res<()> { self.build(&cs, &self.public(), None) }
}
#[allow(clippy::too_many_arguments)]
pub fn public(l: &Lang, until: u64, marks: &[Fr], once: &[Fr], scope: Fr, ask: Fr, root: Fr, publics: &[Fr], outs: &[Fr]) -> Vec<Fr> {
    // everyone still knows the values; only their hash enters the proof, and the verifier computes the hash itself
    let (own, bans) = publics.split_at(if l.wide { l.publics.len().min(publics.len()) } else { 0 });
    let all = if l.wide { vec![h(1202, own)] } else { vec![] };
    [&[Fr::from(until)], marks, once, &[scope, ask], &[root][..l.list as usize], &all, bans, outs].concat()
}

/// Makes the keys. Whoever runs the setup can forge proofs; this does not matter if it is the verifier itself.
pub fn setup(l: &Lang) -> Result<Vec<u8>, String> {
    let c = Circuit::empty(l.clone());
    c.size()?;
    let (pk, _) = Groth16::<Bn254>::circuit_specific_setup(c, &mut rand::rngs::OsRng).map_err(|e| format!("could not set up the program: {e}"))?;
    let mut b = vec![];
    pk.serialize_uncompressed(&mut b).map_err(|e| e.to_string())?;
    Ok(b)
}
const PACKED: &[u8] = b"zkp-pk2\0";
/// Most points in an array of a key. An empty point takes a single bit, so a small file could demand a lot of memory.
const MAX_POINTS: usize = 1 << 18;
/// The compact form of a proving key for the wire: only the x and sign of each point, and a single bit for empty points. `keys` reads both.
pub fn pack(k: &zk::Keys) -> Option<Vec<u8>> {
    fn put<A: AffineRepr>(o: &mut Vec<u8>, v: &[A]) -> Option<()> {
        if v.len() > MAX_POINTS { return None; }
        o.extend((v.len() as u32).to_le_bytes());
        o.extend(v.chunks(8).map(|c| c.iter().enumerate().fold(0u8, |b, (i, p)| b | (!p.is_zero() as u8) << i)));
        for p in v { if !p.is_zero() { p.serialize_compressed(&mut *o).ok()?; } }
        Some(())
    }
    let (k, mut o) = (&k.pk, vec![]);
    o.extend(PACKED);
    k.vk.serialize_compressed(&mut o).ok()?;
    (k.beta_g1, k.delta_g1).serialize_compressed(&mut o).ok()?;
    put(&mut o, &k.a_query)?;
    put(&mut o, &k.b_g1_query)?;
    put(&mut o, &k.b_g2_query)?;
    put(&mut o, &k.h_query)?;
    put(&mut o, &k.l_query)?;
    Some(o)
}
fn unpack(mut b: &[u8]) -> Option<zk::Keys> {
    /// Each point is decoded and checked on its own (on the curve, in the right subgroup); the work is split among cores.
    fn get<A: AffineRepr>(b: &mut &[u8]) -> Option<Vec<A>> {
        let (n, rest) = b.split_at_checked(4)?;
        let n = u32::from_le_bytes(n.try_into().ok()?) as usize;
        if n > MAX_POINTS { return None; }
        let (bits, rest) = rest.split_at_checked(n.div_ceil(8))?;
        let full: Vec<usize> = (0..n).filter(|i| bits[i / 8] >> (i % 8) & 1 == 1).collect();
        // the spare bits of the last byte are 0: so the same key has a single spelling
        if bits.iter().map(|x| x.count_ones() as usize).sum::<usize>() != full.len() { return None; }
        let size = A::zero().compressed_size();
        let (body, rest) = rest.split_at_checked(full.len() * size)?;
        *b = rest;
        let one = |x: &[u8]| A::deserialize_compressed(x).ok().filter(|p| !p.is_zero());
        let each = full.len().div_ceil(std::thread::available_parallelism().map_or(1, |n| n.get())).max(256);
        let parts: Option<Vec<Vec<A>>> = std::thread::scope(|s| {
            let t: Vec<_> = body.chunks(each * size).map(|c| s.spawn(move || c.chunks(size).map(one).collect::<Option<Vec<A>>>())).collect();
            t.into_iter().map(|t| t.join().ok()?).collect()
        });
        let mut out = vec![A::zero(); n];
        for (i, p) in full.into_iter().zip(parts?.into_iter().flatten()) { out[i] = p; }
        Some(out)
    }
    // The decoder trusts the length inside the verifying key and allocates that much memory: a made-up number would crash the client.
    let fixed = 32 + 3 * 64;
    let n = u64::from_le_bytes(b.get(fixed..fixed + 8)?.try_into().ok()?);
    if n > ((b.len() - fixed - 8) / 32) as u64 { return None; }
    let vk = VerifyingKey::<Bn254>::deserialize_compressed(&mut b).ok()?;
    let (beta_g1, delta_g1) = <(ark_bn254::G1Affine, ark_bn254::G1Affine)>::deserialize_compressed(&mut b).ok()?;
    let pk = ProvingKey::<Bn254> { vk, beta_g1, delta_g1, a_query: get(&mut b)?, b_g1_query: get(&mut b)?, b_g2_query: get(&mut b)?, h_query: get(&mut b)?, l_query: get(&mut b)? };
    if !b.is_empty() { return None; }
    Some(zk::Keys { vk: prepare_verifying_key(&pk.vk), pk })
}
/// A proving key from a stranger. Length fields are tested first: the decoder would trust them and allocate memory.
pub fn keys(b: &[u8]) -> Option<zk::Keys> {
    if let Some(b) = b.strip_prefix(PACKED) { return unpack(b); }
    let mut at = 64 + 3 * 128;
    for (i, size) in [64, 64, 64, 128, 64, 64].into_iter().enumerate() {
        if i == 1 { at += 2 * 64; } // beta_g1, delta_g1
        let n = u64::from_le_bytes(b.get(at..at + 8)?.try_into().ok()?);
        if n > (b.len() / size) as u64 { return None; }
        at += 8 + n as usize * size;
    }
    if at != b.len() { return None; }
    let pk = ProvingKey::<Bn254>::deserialize_uncompressed(b).ok()?;
    Some(zk::Keys { vk: prepare_verifying_key(&pk.vk), pk })
}
pub fn vk(k: &zk::Keys) -> Vec<u8> { let mut b = vec![]; k.pk.vk.serialize_compressed(&mut b).unwrap(); b }
/// Proof of a `solve`d program. The key may come from someone malicious. If delta is not zero, the blindings make A and B uniform, and the
/// verification equation determines C. So delta is checked and the proof is verified here before it is shown; if it fails nothing is sent.
pub fn prove(k: &zk::Keys, c: Circuit) -> Result<Vec<u8>, String> {
    let bad = || "the site's proving key is damaged".to_string();
    if k.pk.delta_g1.is_zero() || k.pk.vk.delta_g2.is_zero() || k.pk.vk.gamma_g2.is_zero() { return Err(bad()); }
    let p = c.public();
    let proof = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| zk::prove(k, c))).map_err(|_| bad())?;
    if zk::verify(k, &p, &proof) { Ok(proof) } else { Err(bad()) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_ff::Field;
    /// A cheating client chooses quotient and remainder itself; the circuit accepts only the right pair.
    #[test]
    fn a_made_up_quotient_is_rejected() {
        let ok = |a: Fr, b: Fr, q: Fr, r: Fr| { let cs = ConstraintSystem::new_ref(); let (a, b) = (wit(&cs, a).unwrap(), wit(&cs, b).unwrap()); let _ = divided(&cs, &a, &b, q, r).unwrap(); cs.is_satisfied().unwrap() };
        let f = |n: u128| Fr::from(n);
        assert!(ok(f(7), f(2), f(3), f(1)) && ok(f(6), f(3), f(2), f(0)));
        for (q, r) in [(f(2), f(3)), (f(4), -f(1)), (f(0), f(7)), (f(3), f(0)), (f(7) / f(2), f(0)), ((f(7) - f(1)) / f(2) + f(1), f(1))] { assert!(!ok(f(7), f(2), q, r), "{q} {r}"); }
        assert!(!ok(f(7), f(3), f(7) * f(3).inverse().unwrap(), f(0))); // the inverse in the field
        assert!(!ok(f(6), f(3), f(1), f(3))); // r = b
        for q in [0, 1, 5] { assert!(!ok(f(5), f(0), f(q), f(5)) && !ok(f(0), f(0), f(q), f(0))); }
        assert!(!ok(f(1 << 64), f(2), f(1 << 63), f(0))); // a outside its bound
    }
}
#[cfg(test)]
mod pick_tests {
    use super::*;
    /// A prover that fills the bits for another index cannot have the element it likes read.
    #[test]
    fn a_lying_index_is_refused() {
        for at in 0..7u64 { for is in 0..7u64 {
            let cs = ConstraintSystem::new_ref();
            let v = wit(&cs, at.into()).unwrap();
            hot(&cs, &v, Some(is.into()), 5).unwrap();
            assert_eq!(cs.is_satisfied().unwrap(), at == is && (1..=5).contains(&at), "{at} {is}");
        } }
    }
}
#[cfg(test)]
mod pack_tests {
    use super::*;
    use ark_ff::{Field, UniformRand};
    /// The compact form is the same key; a file that is cut, extended, damaged or lying about lengths does not decode.
    #[test]
    fn a_packed_key_is_the_same_key_or_nothing() {
        let l = Lang::parse("public p[3]\nsecret i\nsecret v\nassert pick(p, i) == v and v > 3\noutput y = hash(v)").unwrap();
        let raw = setup(&l).unwrap();
        let k = keys(&raw).unwrap();
        let b = pack(&k).unwrap();
        assert!(k.pk.b_g2_query.iter().any(|p| p.is_zero()) && 2 * b.len() < raw.len());
        let back = |b: &[u8]| keys(b).map(|k| { let mut o = vec![]; k.pk.serialize_uncompressed(&mut o).unwrap(); o });
        assert!(back(&b).unwrap() == raw && pack(&keys(&b).unwrap()).unwrap() == b);
        for n in (0..b.len()).step_by(b.len() / 40).chain(b.len() - 9..b.len()) { assert!(keys(&b[..n]).is_none(), "{n}"); }
        assert!(keys(&[&b[..], &[0]].concat()).is_none());
        // a file with one bit changed either does not decode or is another key: no two files give the same key
        for i in (8..b.len()).step_by(b.len() / 60) { let mut x = b.clone(); x[i] ^= 1 << (i % 8); assert!(back(&x).is_none_or(|o| o != raw), "{i}"); }
        let at = 8 + 32 + 3 * 64 + 8 + 32 * k.pk.vk.gamma_abc_g1.len() + 64; // length of a_query
        let n = u32::from_le_bytes(b[at..at + 4].try_into().unwrap()) as usize;
        assert_eq!(n, k.pk.a_query.len());
        // a file full of empty points that demands much memory for its size
        let many = |n: usize| { let mut x = b[..at].to_vec(); for _ in 0..5 { x.extend((n as u32).to_le_bytes()); x.extend(vec![0; n.div_ceil(8)]); } x };
        assert!(keys(&many(1000)).is_some() && keys(&many(MAX_POINTS)).is_some() && keys(&many(MAX_POINTS + 1)).is_none());
        let mut x = b.clone();
        // 2^40 points: Linux refuses the memory and the process dies, macOS promises it; 2^64 - 1 panics everywhere
        for n in [1 << 40, u64::MAX, k.pk.vk.gamma_abc_g1.len() as u64 + 1] {
            x[8 + 32 + 3 * 64..][..8].copy_from_slice(&n.to_le_bytes());
            assert!(keys(&x).is_none(), "{n}");
        }
        // spare bits, and an empty point counted as present
        let mut k3 = keys(&b).unwrap();
        while k3.pk.a_query.len() % 8 != 3 { k3.pk.a_query.push(ark_bn254::G1Affine::zero()); }
        let mut x = pack(&k3).unwrap();
        assert!(keys(&x).is_some());
        x[at + 4 + k3.pk.a_query.len() / 8] |= 0x80;
        assert!(keys(&x).is_none());
        let mut zero = vec![]; ark_bn254::G1Affine::zero().serialize_compressed(&mut zero).unwrap();
        let mut x = b.clone(); x[at + 4 + n.div_ceil(8)..][..32].copy_from_slice(&zero);
        assert!(keys(&x).is_none());
        // a G2 point on the curve but not in the right subgroup
        let odd = loop {
            let x = ark_bn254::Fq2::rand(&mut rand::rngs::OsRng);
            let y = (x * x * x + <ark_bn254::g2::Config as ark_ec::short_weierstrass::SWCurveConfig>::COEFF_B).sqrt();
            if let Some(y) = y { let p = ark_bn254::G2Affine::new_unchecked(x, y); if !p.is_in_correct_subgroup_assuming_on_curve() { break p; } }
        };
        let mut bad = k; let i = bad.pk.b_g2_query.iter().position(|p| !p.is_zero()).unwrap();
        bad.pk.b_g2_query[i] = odd;
        assert!(keys(&pack(&bad).unwrap()).is_none());
    }
}
