//! Letter: proofs without a server. The asker prepares a request file, the answerer returns an answer file; both travel by any means (e-mail, USB).
//!
//! If the asker made the proving key, the answer is a proof ONLY to them: whoever prepared the request could also forge an answer. If the key was made
//! together (`setup`), the asker can turn the answer into a public certificate (`publish`), and anyone who sees the setup transcript can check it (`confirm`).
//! The answer is bound to every byte of the request (`id`): it cannot be moved to another request. The scope also derives from `id`: two answers by one person to the same request
//! carry the same mark, while answers to different requests cannot be linked.
//! The answer is encrypted to the X25519 key in the request: someone on the way cannot read the `output` values. It does not hide who sent it.
//! With no live connection a middleman cannot be stopped: B can pass A's request to C as its own and give C's answer to A.
//! The only defence is the name written in the request and shown on the consent screen.
use crate::{lang::{self, Lang}, list::List, run, setup::Setup, web::{bad, open, pack, split, Card, Seal, MAX_PAGE}, wire::*, zk};
use ark_bn254::Fr;
use sha2::{Digest, Sha256};
use x25519_dalek::{PublicKey, StaticSecret};

const REPLY: &str = "zkp-reply-v1";
const PROOF: &str = "zkp-proof-v1";
/// Largest size of a request file: key, list and header
pub const MAX: usize = MAX_PAGE + (1 << 20);
#[derive(Clone)]
pub struct Request { /** who is asking, and for what */ pub name: String, pub l: Lang, pub public: Vec<Fr>, pub list: Option<List>, /** proving key */ pub pk: Vec<u8>, /** key the answers are encrypted to; new for every request, so two requests are never the same */ to: [u8; 32] }
type R<T> = Result<T, String>;
fn fits(l: &Lang) -> R<()> {
    if !l.gives.is_empty() || !l.takes.is_empty() || l.tally.is_some() { return Err("give, send, take and tally cannot be used in letters: they need relays".into()); }
    if l.unbanned || l.turns > 0 { return Err("unbanned and times are only for pages".into()); }
    Ok(())
}
impl Request {
    /// Makes the key here, or takes it from a finished joint `setup`. The second value is the secret key that opens the answers.
    pub fn new(name: &str, program: &str, public: Vec<Fr>, list: Option<List>, setup: Option<&Setup>) -> R<(Request, [u8; 32])> {
        let l = Lang::parse(program)?;
        fits(&l)?;
        if l.list && list.is_none() { return Err("the program asks for a list".into()); }
        let list = list.filter(|_| l.list);
        let pk = match setup {
            None => lang::setup(&l)?,
            Some(s) => { let mut b = vec![]; ark_serialize::CanonicalSerialize::serialize_uncompressed(s.done()?, &mut b).map_err(|e| e.to_string())?; b }
        };
        let pk = lang::keys(&pk).and_then(|k| lang::pack(&k)).ok_or("program too large")?;
        if pk.len() > MAX_PAGE { return Err("program too large".into()); }
        let key = StaticSecret::random_from_rng(rand::rngs::OsRng);
        let q = Request { name: name.into(), l, public, list, pk, to: PublicKey::from(&key).to_bytes() };
        Request::parse(&q.bytes()).map(|_| (q, key.to_bytes()))
    }
    pub fn bytes(&self) -> Vec<u8> {
        let list = self.list.as_ref().map_or(vec![], |l| l.bytes());
        pack(&Msg::new("zkp-ask-v1").with("name", &self.name).with("program", hex(self.l.text.as_bytes())).with("public", frs(&self.public)).with("list", list.len().to_string()).with("to", hex(&self.to)), &[list, self.pk.clone()].concat())
    }
    pub fn parse(b: &[u8]) -> R<Request> {
        if b.len() > MAX { return Err("request file too large".into()); }
        let (m, body) = open(b).map_err(|_| "not a request file")?;
        if m.head != "zkp-ask-v1" { return Err("not a request file".into()); }
        let text = unhex(m.get("program")?).and_then(|p| String::from_utf8(p).ok()).ok_or("damaged program")?;
        let l = Lang::parse(&text)?;
        if l.text != text { return Err("the program contains a comment: the text shown and the text approved must be the same".into()); }
        fits(&l)?;
        let (public, name) = (m.frs("public")?, m.get("name")?.to_string());
        let to = unhex(m.get("to")?).and_then(|b| b.try_into().ok()).ok_or("damaged encryption key")?;
        if public.len() != l.publics.len() { return Err("wrong number of public values".into()); }
        if name.trim().is_empty() || name.chars().any(char::is_control) || name.len() > 200 { return Err("name is empty, damaged or too long".into()); }
        let (a, pk) = m.get("list")?.parse().ok().and_then(|n| body.split_at_checked(n)).ok_or("request file is incomplete")?;
        let list = if a.is_empty() { None } else { Some(List::read(a).ok_or("the list's signature does not match")?) };
        if l.list != list.is_some() { return Err("its list is missing or not needed".into()); }
        let q = Request { name, l, public, list, pk: pk.to_vec(), to };
        // the same request has a single spelling: `id` covers everything that is read
        if q.bytes() == b { Ok(q) } else { Err("request file is damaged".into()) }
    }
    /// The consent code, `ask` and the scope derive from this.
    pub fn id(&self) -> String { hex(&Sha256::digest([&b"zkp-letter-v0|"[..], &self.bytes()].concat())) }
    fn tag(&self, what: &str) -> Fr { zk::to_field(format!("zkp-letter-v0|{what}|{}", self.id()).as_bytes()) }
    fn root(&self) -> Fr { self.list.as_ref().map_or(0u64.into(), |l| zk::tree(&l.leaves, None).0) }
    /// Consent screen
    pub fn describe(&self) -> String {
        let mut o = vec![format!("asked by (their own claim): {}", self.name)];
        o.extend(self.l.text.lines().map(|x| format!("  {x}")));
        o.extend(self.l.shown(&self.public).iter().map(|v| format!("  ({v})")));
        if let Some(l) = &self.list { o.push(format!("  (the list has {} people{})", l.alive(), if l.alive() < 50 { "; very short, you may be guessed" } else { "" })); }
        o.extend(self.l.told().iter().map(|t| format!("  sent in the clear: {t}")));
        if self.l.marks > 0 { o.push("  if you answer this request twice, both answers can be seen to come from the same person".into()); }
        o.push("  the asker can show your answer (with what is sent in the clear) to others as evidence".into());
        o.push("  Do not answer if you do not know the asker: they could pass your answer off as their own proof.".into());
        o.join("\n")
    }
    /// If `card.allow` is not this request's `id`, nothing is produced.
    pub fn reply(&self, card: &Card) -> R<Msg> {
        let id = self.id();
        if card.allow.as_ref() != Some(&id) { return Err(format!("you have not consented to this request.\n{}\nconsent code: {id}", self.describe())); }
        if let Some(l) = &self.list { card.trusts(l)?; }
        let c = card.fill(self.l.clone(), &self.public, self.list.as_ref().map_or(&[], |l| &l.leaves), &[], &[], 0, self.tag("SCOPE"), self.tag("ASK"), None)?;
        let k = lang::keys(&self.pk).ok_or("the proving key in the request is damaged")?;
        let (marks, outs) = (frs(&c.x.marks), frs(&c.x.outs));
        self.seal(&Msg::new("ANSWER").with("marks", marks).with("outs", outs).with("proof", hex(&lang::prove(&k, c)?)))
    }
    fn lock(&self, dh: &x25519_dalek::SharedSecret, e: &[u8; 32]) -> R<Seal> { Ok(Seal::new(&split(dh).map_err(|e| e.to_string())?, &Sha256::digest([self.id().as_bytes(), e].concat()), "letter")) }
    /// Encrypts the answer to the asker. A new key is made for each answer.
    pub fn seal(&self, m: &Msg) -> R<Msg> {
        let e = StaticSecret::random_from_rng(rand::rngs::OsRng);
        let (p, id) = (PublicKey::from(&e).to_bytes(), self.id());
        let b = self.lock(&e.diffie_hellman(&PublicKey::from(self.to)), &p)?.put(m.encode().as_bytes(), id.as_bytes());
        Ok(Msg::new(REPLY).with("ask", id).with("key", hex(&p)).with("box", hex(&b)))
    }
    pub fn unseal(&self, key: &[u8; 32], m: &Msg) -> R<Msg> {
        if m.head != REPLY { return Err("not an answer file".into()); }
        let id = self.id();
        if m.get("ask")? != id { return Err("an answer to another request".into()); }
        let (p, b): ([u8; 32], _) = (unhex(m.get("key")?).and_then(|b| b.try_into().ok()).ok_or("damaged answer")?, unhex(m.get("box")?).ok_or("damaged answer")?);
        let t = self.lock(&StaticSecret::from(*key).diffie_hellman(&PublicKey::from(p)), &p)?.get(&b, id.as_bytes()).map_err(|_| "could not open the answer: damaged")?;
        String::from_utf8(t).ok().and_then(|t| Msg::parse(&t)).ok_or("damaged answer".into())
    }
    /// Checks answers in order. The request must be read from the file the asker KEPT THEMSELVES; `key` belongs to it.
    pub fn check(&self, key: &[u8; 32], replies: &[Msg]) -> R<Vec<R<Vec<(String, Fr)>>>> {
        if PublicKey::from(&StaticSecret::from(*key)).to_bytes() != self.to { return Err("the secret key does not belong to this request: the request file was changed or is someone else's".into()); }
        self.judge(replies.iter().map(|m| self.unseal(key, m)))
    }
    fn vk(&self) -> R<Vec<u8>> { Ok(lang::vk(&lang::keys(&self.pk).ok_or("the proving key in the request is damaged")?)) }
    /// Turns a valid answer into an unencrypted certificate.
    pub fn publish(&self, key: &[u8; 32], reply: &Msg) -> R<Msg> {
        self.check(key, std::slice::from_ref(reply))?.remove(0)?;
        Ok(Msg { head: PROOF.into(), ..self.unseal(key, reply)? }.with("ask", self.id()))
    }
    /// Checks certificates as a third party. `s`: a verified transcript; the key in the request must come from it, otherwise the asker could forge certificates.
    pub fn confirm(&self, s: &Setup, docs: &[Msg]) -> R<Vec<R<Vec<(String, Fr)>>>> {
        if s.vk()? != self.vk()? { return Err("the key in the request did not come from this setup: the asker could forge certificates".into()); }
        let id = self.id();
        self.judge(docs.iter().map(|m| if m.head != PROOF { Err("not a certificate".into()) } else if m.get("ask")? != id { Err("a certificate for another request".into()) } else { Ok(m.clone()) }))
    }
    fn judge(&self, answers: impl Iterator<Item = R<Msg>>) -> R<Vec<R<Vec<(String, Fr)>>>> {
        let vk = self.vk()?;
        let (scope, ask, root, mut seen) = (self.tag("SCOPE"), self.tag("ASK"), self.root(), vec![]);
        Ok(answers.map(|m| {
            let m = m?;
            let (marks, outs, proof) = (m.frs("marks")?, m.frs("outs")?, unhex(m.get("proof")?).ok_or("damaged proof")?);
            let ok = marks.len() == self.l.marks && outs.len() == self.l.outputs.len() && run::verify(&vk, &lang::public(&self.l, 0, &marks, &[], scope, ask, root, &self.public, &outs), &proof);
            if !ok { return Err("invalid proof".into()); }
            if marks.iter().any(|x| seen.contains(x)) { return Err("this person has already answered; not counted".into()); }
            seen.extend(marks);
            Ok(self.l.outputs.iter().cloned().zip(outs).collect())
        }).collect())
    }
}
/// A request from disk; its size is checked before reading.
pub fn read(p: &std::path::Path) -> std::io::Result<Request> { if std::fs::metadata(p)?.len() > MAX as u64 { return Err(bad("request file too large")); } Request::parse(&std::fs::read(p)?).map_err(bad) }
