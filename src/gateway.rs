//! Browser bridge: `http://127.0.0.1:PORT/<ticket>/<key>@server:port/path` -> `zkp://...`. Open to this machine only.
//! The `ticket` changes on every start: another website being visited cannot know the address, nor use the bridge through an image or a link.
//!
//! To the browser all sites look like one origin; so pages are shown in a `sandbox`: they cannot run code, submit forms or read each other.
//! A proof is shown only through the button on the consent screen; the button carries a secret made when the bridge starts and present only on that screen.
use crate::{lang::{Lang, AGE, MEMBER}, web::*, wire::hex};
use ark_bn254::Fr;
use std::io::{BufRead, BufReader, Read, Result, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::{Arc, Mutex};

pub struct Gateway { /** None: public pages only */ card: Option<Card>, secret: String, ticket: String, port: u16 }
/// Learns the condition, shows nothing.
struct Peek(Mutex<Option<Need>>);
impl Wallet for Peek { fn prove(&self, _: &Url, n: &Need, _: Fr, _: Fetch) -> std::result::Result<Shown, String> { *self.0.lock().unwrap() = Some(n.clone()); Err(String::new()) } }
pub fn esc(s: &str) -> String { s.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;").replace('"', "&quot;").replace('\'', "&#39;") }
/// None for a malformed %-sequence.
fn unpercent(s: &str) -> Option<String> {
    let (b, mut o, mut i) = (s.as_bytes(), vec![], 0);
    while i < b.len() {
        if b[i] == b'%' { o.push(u8::from_str_radix(std::str::from_utf8(b.get(i + 1..i + 3)?).ok()?, 16).ok()?); i += 3; } else { o.push(b[i]); i += 1; }
    }
    String::from_utf8(o).ok()
}
fn percent(s: &str) -> String { s.bytes().map(|b| if b.is_ascii_alphanumeric() || b"-._~/@:".contains(&b) { (b as char).to_string() } else { format!("%{b:02X}") }).collect() }
fn local(u: &Url) -> String { format!("{}@{}{}", hex(&u.site), percent(&u.host), percent(&u.path)) }
fn mime(p: &str) -> &'static str {
    match p.rsplit('.').next().unwrap_or("") { "html" => "text/html; charset=utf-8", "css" => "text/css; charset=utf-8", "png" => "image/png", "jpg" | "jpeg" => "image/jpeg", "gif" => "image/gif", "webp" => "image/webp", "txt" | "md" => "text/plain; charset=utf-8", _ => "application/octet-stream" }
}
const OWN: &str = "default-src 'none'; style-src 'unsafe-inline'; form-action 'self'; frame-ancestors 'none'; base-uri 'none'";
/// `sandbox`: no scripts, forms or shared origin; links work.
const FOREIGN: &str = "sandbox; default-src 'none'; img-src 'self'; style-src 'self' 'unsafe-inline'; form-action 'none'; frame-ancestors 'none'; base-uri 'none'";
struct Reply { code: &'static str, kind: &'static str, csp: &'static str, to: Option<String>, body: Vec<u8> }
fn note(code: &'static str, title: &str, html: &str) -> Reply {
    let body = format!("<!doctype html><html lang=en><meta charset=utf-8><meta name=viewport content='width=device-width'><title>{0}</title><style>body{{font:17px/1.55 system-ui,sans-serif;max-width:34rem;margin:12vh auto;padding:0 1.2rem;color:#1b1f24;background:#fff}}h1{{font-size:1.5rem;line-height:1.25}}code{{font-size:.85em;overflow-wrap:anywhere;color:#555}}button{{font:inherit;padding:.6rem 1.1rem;border:0;border-radius:6px;background:#0b5c4a;color:#fff;cursor:pointer}}button:focus-visible{{outline:3px solid #7cc4b2}}li{{margin:.35rem 0}}input{{font:inherit;padding:.45rem;margin-top:.3rem}}pre{{font-size:.85em;white-space:pre-wrap;overflow-wrap:anywhere;padding:.7rem;border:1px solid #8885;border-radius:6px}}@media(prefers-color-scheme:dark){{body{{background:#14171a;color:#e8eaed}}code{{color:#a8b0b8}}button{{background:#2a9d83;color:#04120e}}}}</style><h1>{0}</h1>{html}", esc(title)).into_bytes();
    Reply { code, kind: "text/html; charset=utf-8", csp: OWN, to: None, body }
}
/// A form field: a single number, or the numbers of an array (`k#0`, `k#1`, ..). One piece that is not a number invalidates the whole field.
fn numbers((k, v): (&str, &str)) -> Option<Vec<(String, u64)>> {
    let v = ["%2C", "%2c", "%0D", "%0d", "%0A", "%0a", "%20", "+", ","].iter().fold(v.to_string(), |v, x| v.replace(x, " "));
    let v = v.split_whitespace().map(|x| x.parse().ok()).collect::<Option<Vec<u64>>>()?;
    Some(if v.len() == 1 { vec![(k.into(), v[0])] } else { v.into_iter().enumerate().map(|(i, x)| (format!("{k}#{i}"), x)).collect() })
}
impl Gateway {
    pub fn new(card: Option<Card>, port: u16) -> Self { Gateway { card, secret: hex(&rand::random::<[u8; 32]>()), ticket: hex(&rand::random::<[u8; 16]>()), port } }
    /// The bridge's entry address
    pub fn home(&self) -> String { format!("http://127.0.0.1:{}/{}/", self.port, self.ticket) }
    fn page(&self, asked: &Url, (u, body): (Url, Vec<u8>), shown: bool) -> Reply {
        // Goes to the real path so relative links resolve correctly; a page obtained with a proof cannot be requested again and is shown as is.
        if u != *asked && !shown { return Reply { code: "302 Found", kind: "text/plain", csp: OWN, to: Some(format!("/{}/{}", self.ticket, local(&u))), body: vec![] }; }
        let kind = mime(&u.path);
        // The ticket is not written into the page text; links are made relative.
        let up = "../".repeat(u.path.matches('/').count());
        let body = match String::from_utf8(body) {
            Ok(t) if kind.starts_with("text/html") => t.replace("\"zkp://", &format!("\"{up}")).replace("'zkp://", &format!("'{up}")).into_bytes(),
            Ok(t) => t.into_bytes(),
            Err(e) => e.into_bytes(),
        };
        Reply { code: "200 OK", kind, csp: FOREIGN, to: None, body }
    }
    fn fail(&self, e: std::io::Error) -> Reply {
        let e = e.to_string();
        match &e[..] {
            "404 NO_PAGE" => note("404 Not Found", "No such page", "<p>The site has no page at this address.</p>"),
            crate::web::UNGUARDED => note("503 Service Unavailable", "The site cannot record entries right now", "<p>Your entry was not used up. Try again shortly with the same answer.</p>"),
            "409 ALREADY_ENTERED" => note("403 Forbidden", "Your entry has been used", "<p>This page can be opened a limited number of times and you have already used yours.</p>"),
            _ => note("502 Bad Gateway", "The page could not be opened", &format!("<p>{}</p>", esc(&e))),
        }
    }
    fn open(&self, u: &Url, form: Option<&str>) -> Reply {
        if let Some(f) = form {
            let get = |k: &str| f.split('&').find_map(|x| x.strip_prefix(k)?.strip_prefix('='));
            let same = get("consent").is_some_and(|t| t.len() == self.secret.len() && t.bytes().zip(self.secret.bytes()).fold(0, |a, (x, y)| a | (x ^ y)) == 0);
            let (Some(card), true, Some(ne)) = (&self.card, same, get("need")) else { return note("403 Forbidden", "Consent is not valid", "<p>Open the address again and approve it on the consent screen.</p>") };
            // `allow` is only the condition seen on the screen; if the site changes it meanwhile, the wallet shows nothing.
            let typed = f.split('&').filter_map(|x| x.strip_prefix("i_")?.split_once('=')).filter_map(numbers).flatten().collect();
            let card = Card { allow: Some(ne.into()), typed, ..card.clone() };
            return match visit(u, &card) { Ok(x) => self.page(u, x, true), Err(e) => self.fail(e) };
        }
        let peek = Peek(Mutex::new(None));
        let r = visit(u, &peek);
        let Some(n) = peek.0.into_inner().unwrap() else { return match r { Ok(x) => self.page(u, x, false), Err(e) => self.fail(e) } };
        let Some(card) = &self.card else { return note("403 Forbidden", "This page asks for a proof", "<p>The bridge was started without a card. To open this with your card, pass <code>--key</code>, <code>--born</code> and <code>--issuer</code>.</p>") };
        let l = match Lang::parse(&n.program) { Ok(l) => l, Err(e) => return note("502 Bad Gateway", "The site's condition could not be understood", &format!("<p>{}</p>", esc(&e))) };
        // If the user has nothing to type, the condition is tried now: if it would fail, the button is never shown, and the site does not learn of it.
        let seen = if l.inputs.is_empty() { match card.preview(u, &n) { Ok(v) => v, Err(e) => return note("403 Forbidden", "This page does not open for you", &format!("<p>{}</p><p>Nothing was sent to the site.</p>", esc(&e))) } } else { vec![] };
        let mut li = String::new();
        if let (Some(x), true) = (&n.list, l.members > 0) { li += &format!("<li>That you are one of the {} people on the issuer's list</li>", x.alive()); }
        if l.text == AGE { li += &format!("<li>That you were born in <b>{}</b> or earlier</li>", n.public[0]); }
        else if l.text != MEMBER {
            let p: String = l.shown(&n.public).iter().map(|v| format!("<br><code>{v}</code>")).collect();
            li += &format!("<li>That the conditions of this program hold:<pre>{}</pre>{}</li>", esc(&l.text), if p.is_empty() { p } else { format!("Public values:{p}") });
        }
        if l.unbanned { li += &format!("<li>{}</li>", esc(&ban_note(&n))); }
        for (i, t) in l.told().iter().enumerate() {
            li += &format!("<li><b>Sent in the clear:</b> <code>{}</code>{}</li>", esc(t), seen.get(i).map_or(String::new(), |v| format!(", that is <b>{}</b>", v.1)));
        }
        let ask: String = l.grouped(l.inputs.iter().map(|x| &x.0)).into_iter().map(|(k, a)| if let Some((q, n)) = a { format!("<p><label for='i_{k}'>The site asks: {} ({n} numbers; separate with commas, spaces or lines)</label><br><textarea id='i_{k}' name='i_{k}' rows=9 cols=24 inputmode=numeric required autocomplete=off></textarea></p>", esc(q)) } else { let q = &l.inputs.iter().find(|x| x.0 == k).unwrap().1; format!("<p><label for='i_{k}'>The site asks: {}</label><br><input id='i_{k}' name='i_{k}' inputmode=numeric pattern='[0-9]+' required autocomplete=off></p>", esc(q)) }).collect();
        let again = match n.once {
            Once::No => "Your visits cannot be linked to each other.".to_string(),
            o if l.turns > 0 => format!("You can enter this page {}. The site cannot link these entries to each other. If the connection breaks, one entry is lost.", limit(o, l.turns)),
            Once::Ever => "You can enter this page only once. If the connection breaks, the entry is lost.".into(),
            Once::Day(_) => "You can enter this page once a day. If the connection breaks, that day's entry is lost.".into(),
        };
        // A small crowd does not hide the person; saying "your name is not included" without saying this would mislead.
        let few = if n.list.as_ref().is_some_and(|l| l.alive() < 50) { "<p><b>Warning:</b> the list is very short. The site may guess who you are.</p>" } else { "" };
        note("200 OK", "This page asks for a proof", &format!("<p><code>{}</code></p><p>The site will learn:</p><ul>{li}</ul>{few}<p>The proof does not contain your name or number; the site does see your computer's network address. {again}</p><form method=post><input type=hidden name=consent value={}><input type=hidden name=need value={}>{ask}<button>Show the proof and open the page</button></form>",
            esc(&format!("zkp://{}@{}{}", hex(&u.site), u.host, u.path)), self.secret, n.id()))
    }
    fn answer(&self, s: &TcpStream) -> Result<()> {
        s.set_read_timeout(Some(std::time::Duration::from_secs(10)))?;
        let (mut r, mut lines) = (BufReader::new(s.take(32 << 10)), vec![]);
        loop {
            let mut l = String::new();
            if r.read_line(&mut l)? == 0 { return Ok(()); }
            let l = l.trim_end().to_string();
            if l.is_empty() { break; }
            lines.push(l);
        }
        let head = |k: &str| lines.iter().skip(1).filter_map(|l| l.split_once(':')).find(|(n, _)| n.eq_ignore_ascii_case(k)).map(|(_, v)| v.trim());
        let w: Vec<_> = lines.first().map_or(vec![], |l| l.split(' ').collect());
        let reply = 'r: {
            // A request under another name (DNS rebinding) may come from a site that takes the bridge for its own page.
            if head("host") != Some(&format!("127.0.0.1:{}", self.port)) { break 'r note("421 Misdirected Request", "Wrong address", "<p>The bridge opens only at 127.0.0.1.</p>"); }
            let [method, target, _] = w[..] else { break 'r note("400 Bad Request", "Request not understood", "") };
            let Some(target) = target.strip_prefix('/').and_then(|t| t.strip_prefix(&self.ticket[..])).and_then(|t| t.strip_prefix('/')) else {
                break 'r note("403 Forbidden", "Bridge address incomplete", "<p>Open the address printed in the window that started the bridge.</p>") };
            if target.is_empty() { break 'r note("200 OK", "Open a zkp:// address", "<form method=get><p><label for=a>Address</label><br><input id=a name=address required placeholder='zkp://…' style='font:inherit;width:100%;box-sizing:border-box;padding:.5rem'></p><button>Open</button></form>"); }
            if let Some(q) = target.strip_prefix("?address=") {
                break 'r match unpercent(&q.replace('+', "%20")).and_then(|a| Url::parse(a.trim())) {
                    Some(u) => Reply { code: "302 Found", kind: "text/plain", csp: OWN, to: Some(format!("/{}/{}", self.ticket, local(&u))), body: vec![] },
                    None => note("400 Bad Request", "Damaged address", "<p>Expected form: <code>zkp://&lt;64-digit key&gt;@server:port/page</code></p>"),
                };
            }
            let Some(u) = unpercent(target).and_then(|t| Url::parse(&format!("zkp://{t}"))) else { break 'r note("404 Not Found", "Damaged address", "<p>Expected form: <code>zkp://&lt;64-digit key&gt;@server:port/page</code></p>") };
            match method {
                "GET" => self.open(&u, None),
                "POST" => {
                    let n: usize = head("content-length").and_then(|n| n.parse().ok()).unwrap_or(0);
                    if n > 4096 { break 'r note("413 Content Too Large", "Request too long", ""); }
                    let mut b = vec![0; n];
                    r.read_exact(&mut b)?;
                    self.open(&u, Some(&String::from_utf8_lossy(&b)))
                }
                _ => note("405 Method Not Allowed", "Not supported", ""),
            }
        };
        let to = reply.to.map_or(String::new(), |t| format!("Location: {t}\r\n"));
        let h = format!("HTTP/1.1 {}\r\nContent-Type: {}\r\nContent-Length: {}\r\n{to}Content-Security-Policy: {}\r\nX-Content-Type-Options: nosniff\r\nX-DNS-Prefetch-Control: off\r\nReferrer-Policy: no-referrer\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n", reply.code, reply.kind, reply.body.len(), reply.csp);
        let mut s = s;
        s.write_all(h.as_bytes())?;
        s.write_all(&reply.body)
    }
    pub fn serve(self: Arc<Self>, l: TcpListener) { for s in l.incoming().flatten() { let me = self.clone(); std::thread::spawn(move || { let _ = me.answer(&s); }); } }
}
