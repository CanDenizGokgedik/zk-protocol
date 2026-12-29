//! Encrypted connection to a relay, and a connection through another relay. This is not an existing library and has not been audited.
//!   1. client: E     2. relay: F, signature(net, relay key, E, F)     key: DH(E, F)
//!   3. client: {request}     4. relay: {answer}
//!
//! The signing key in the network file identifies the relay. E and F are ephemeral: recorded traffic stays closed even if the relay's key is stolen later.
//! Encrypted messages are padded to multiples of `BLOCK`; a listener cannot tell approval from rejection by size.
//! On `VIA i` the relay (entry) carries the next four messages to `i` as they are: it cannot read them, and `i` does not see the client's network address.
use crate::{web::{bad, hash, recv, send, split, Seal}, wire::*};
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use std::{io::Result, net::TcpStream};
use x25519_dalek::{EphemeralSecret, PublicKey};

const BLOCK: usize = 4096;
/// Largest size of a frame; the inner connection's frame must fit inside the outer one's.
pub(crate) const MAX: usize = MAX_MSG as usize + 4 * BLOCK;

/// Anything that carries frames: TCP or another encrypted connection
pub trait Wire: Send { fn put(&mut self, b: &[u8]) -> Result<()>; fn get(&mut self) -> Result<Vec<u8>>; }
impl Wire for TcpStream {
    fn put(&mut self, b: &[u8]) -> Result<()> { send(&*self, b) }
    fn get(&mut self) -> Result<Vec<u8>> { recv(&*self, MAX) }
}
pub struct Link { w: Box<dyn Wire>, out: Seal, inn: Seal }
fn hello(net: &str, relay: &VerifyingKey, e: &[u8], f: &[u8]) -> [u8; 32] { hash(&[b"zkp-link-v1", net.as_bytes(), relay.as_bytes(), e, f]) }
/// The signature is separate from approvals, which start with `zkp-v0|`: a handshake cannot make a relay sign a vote.
fn signed(h: &[u8; 32]) -> Vec<u8> { [&b"zkp-link-v1|HELLO|"[..], h].concat() }
impl Link {
    /// Here it becomes certain that the other side owns the `relay` key; the request is sent only after that.
    pub fn dial(mut w: Box<dyn Wire>, net: &str, relay: &VerifyingKey) -> Result<Link> {
        let e = EphemeralSecret::random_from_rng(rand::rngs::OsRng);
        let pe = PublicKey::from(&e);
        w.put(pe.as_bytes())?;
        let b = w.get()?;
        if b.len() != 96 { return Err(bad("damaged handshake")); }
        let f: [u8; 32] = b[..32].try_into().unwrap();
        let h = hello(net, relay, pe.as_bytes(), &f);
        relay.verify_strict(&signed(&h), &Signature::from_bytes(b[32..].try_into().unwrap())).map_err(|_| bad("the relay does not own the key in the network file"))?;
        let k = split(&e.diffie_hellman(&PublicKey::from(f)))?;
        Ok(Link { w, out: Seal::new(&k, &h, "link|client"), inn: Seal::new(&k, &h, "link|relay") })
    }
    pub fn accept(mut w: Box<dyn Wire>, net: &str, key: &SigningKey) -> Result<Link> {
        let e: [u8; 32] = w.get()?.try_into().map_err(|_| bad("damaged handshake"))?;
        let f = EphemeralSecret::random_from_rng(rand::rngs::OsRng);
        let pf = PublicKey::from(&f);
        let h = hello(net, &key.verifying_key(), &e, pf.as_bytes());
        let k = split(&f.diffie_hellman(&PublicKey::from(e)))?;
        w.put(&[&pf.as_bytes()[..], &key.sign(&signed(&h)).to_bytes()].concat())?;
        Ok(Link { w, out: Seal::new(&k, &h, "link|relay"), inn: Seal::new(&k, &h, "link|client") })
    }
    pub fn say(&mut self, m: &Msg) -> Result<()> { self.put(m.encode().as_bytes()) }
    pub fn hear(&mut self) -> Result<Msg> { String::from_utf8(self.get()?).ok().and_then(|s| Msg::parse(&s)).ok_or(bad("damaged message")) }
    /// The entry's job: carrying a four-message conversation. Size and count are limited.
    /// `waiting`: the client has had its turn; waiting for the answer of `to`.
    pub fn carry(&mut self, to: &mut dyn Wire, waiting: &dyn Fn(bool)) -> Result<()> { for _ in 0..2 { to.put(&self.get()?)?; waiting(true); let b = to.get()?; waiting(false); self.put(&b)?; } Ok(()) }
}
impl Wire for Link {
    fn put(&mut self, b: &[u8]) -> Result<()> {
        let mut p = [&(b.len() as u32).to_be_bytes(), b].concat();
        p.resize(p.len().next_multiple_of(BLOCK), 0);
        let c = self.out.put(&p, b"");
        self.w.put(&c)
    }
    fn get(&mut self) -> Result<Vec<u8>> {
        let mut p = self.inn.get(&self.w.get()?, b"")?;
        let n = p.get(..4).map(|n| u32::from_be_bytes(n.try_into().unwrap()) as usize).filter(|n| *n <= p.len() - 4).ok_or(bad("damaged message"))?;
        p.truncate(4 + n);
        Ok(p.split_off(4))
    }
}
