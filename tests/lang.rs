//! The `.zk` language: correct programs, a cheating client, the leak check, malformed text and compatibility with `RUN`.
use ark_bn254::Fr;
use ark_ff::Field;
use ark_relations::r1cs::ConstraintSystem;
use zkproto::{lang::*, run, zk};

fn lang(s: &str) -> Lang { Lang::parse(s).unwrap_or_else(|e| panic!("{e}\n{s}")) }
fn with(s: &str, secret: &[(&str, u64)], public: &[u64]) -> Circuit {
    let mut c = Circuit::empty(lang(s));
    for (k, v) in secret { c.x.secret.insert(k.to_string(), (*v).into()); }
    c.x.public = public.iter().map(|v| Fr::from(*v)).collect();
    (c.x.scope, c.x.ask) = (77.into(), 3.into());
    c
}
fn holds(c: &Circuit, p: &[Fr]) -> bool { let cs = ConstraintSystem::new_ref(); c.constrain(cs.clone(), p).is_ok() && cs.is_satisfied().unwrap() }
/// Is the program satisfied for the given a, b? The solver and the circuit must give the same answer.
fn yes(cond: &str, a: u64, b: u64) -> bool {
    let c = with(&format!("secret a\npublic b\nassert {cond}"), &[("a", a)], &[b]);
    let ok = c.clone().solve(&[]).is_ok();
    assert_eq!(ok, holds(&c, &c.public()), "{cond} {a} {b}");
    ok
}

#[test]
fn conditions_mean_what_they_say() {
    let m = u64::MAX;
    for (a, b) in [(0, 0), (0, 1), (1, 0), (5, 5), (m, m), (0, m), (m, 0), (m - 1, m)] {
        for (op, want) in [("==", a == b), ("!=", a != b), ("<", a < b), ("<=", a <= b), (">", a > b), (">=", a >= b)] {
            assert_eq!(yes(&format!("a {op} b"), a, b), want, "{a} {op} {b}");
            assert_eq!(yes(&format!("not a {op} b"), a, b), !want, "not {a} {op} {b}");
        }
        assert_eq!(yes("a == 0 or b == 0 and a == b", a, b), a == 0 || b == 0 && a == b);
        assert_eq!(yes("(a == 0 or b == 0) and a == b", a, b), (a == 0 || b == 0) && a == b);
        assert_eq!(yes("if(a < b, a, b) == b", a, b), a >= b);
    }
    assert!(yes("a + 2 * 3 == b - -1", 5, 10) && yes("-a + b == 1", 1, 2));
    // a value above 2^64 or below zero cannot be compared: neither answer can be proven
    for c in ["a + 1 > b", "not a + 1 > b", "b - a < 5", "b - a >= 5"] { assert!(!yes(c, m, 1), "{c}"); }
    assert!(yes("hash(a, b) == hash(a, b) and hash(a, b) != hash(b, a) and hash(a) != hash(a, 0) and 'x' != 'y'", 1, 2));
}

/// A cheating client tries changing each of the public values.
#[test]
fn the_circuit_rejects_every_false_statement() {
    let leaves = [card(id(5.into()), &[1990]), card(id(6.into()), &[2015]), 0.into()];
    let base = |sk: u64, born: u64| { let mut c = with(AGE, &[("born", born)], &[2008]); c.x.secret.insert("me".into(), sk.into()); c };
    let c = base(5, 1990).solve(&leaves).unwrap();
    let good = c.public(); // until, mark, scope, ask, root, limit
    assert!(holds(&c, &good) && good[1] == mark(5.into(), 77.into(), 0));
    let put = |i: usize, v: Fr| { let mut p = good.clone(); p[i] = v; holds(&c, &p) };
    assert!(put(5, 1990.into()) && put(5, 9999.into()));
    let bad: [(usize, Fr); 9] = [(1, 0.into()), (1, 1.into()), (1, mark(6.into(), 77.into(), 0)), (1, mark(5.into(), 78.into(), 0)), (1, mark(5.into(), 77.into(), 1)), (2, 0.into()), (4, 1.into()), (5, 1989.into()), (5, -Fr::from(1))];
    for (i, v) in bad { assert!(!put(i, v), "public value {i}"); }
    // on an unlimited page a nonzero mark would let the person be tracked
    let mut free = c.clone();
    free.x.scope = 0.into();
    let mut p = good.clone();
    (p[1], p[2]) = (0.into(), 0.into());
    assert!(holds(&free, &p));
    p[1] = 5.into();
    assert!(!holds(&free, &p));
    // someone else's identity, another year, wrapping around 2^16 or 2^64, a deleted place
    for (sk, born) in [(6, 1990), (5, 1980), (6, 2015)] { assert!(base(sk, born).solve(&leaves).is_err()); }
    for born in [2009u64, 70000, u64::MAX] { assert!(base(5, born).solve(&[card(id(5.into()), &[born])]).is_err(), "{born}"); }
    let mut z = with("secret x\nlist l\nmember x", &[("x", 0)], &[]);
    assert!(z.clone().solve(&leaves).is_err());
    (z.x.root, z.x.paths[0]) = zk::tree(&leaves, Some(2));
    assert!(!holds(&z, &z.public()));
    // an output cannot be made up
    let o = with("secret a\noutput y = a * a", &[("a", 3)], &[]).solve(&[]).unwrap();
    assert_eq!(o.x.outs, [Fr::from(9)]);
    let mut p = o.public();
    *p.last_mut().unwrap() = 10.into();
    assert!(!holds(&o, &p));
}

#[test]
fn identity_cannot_leak_through_a_program() {
    for s in ["output me", "output x = id(me)", "let a = me\nlet b = hash(a, 5)\noutput b", "let c = me < 5\noutput x = if(c, 1, 0)", "output x = card(id(me), 1)", "secret s\noutput x = if(s == me, 1, 0)"] {
        assert!(Lang::parse(s).unwrap_err().contains("derived from me"), "{s}");
    }
    assert_eq!(lang("secret s\noutput x = s # harmless looking remark\noutput s").told(), ["x = s", "s"]);
}

#[test]
fn broken_text_is_refused_not_crashed_on() {
    let long = format!("assert {} == 1", vec!["1"; 900].join("+"));
    let deep = format!("assert {}1{} == 1", "(".repeat(900), ")".repeat(900));
    let nots = format!("assert {} 1 == 1", "not ".repeat(900));
    let minus = format!("assert {}1 == 1", "-".repeat(900));
    for s in ["", "# only a comment", "secret x", "assert", "assert 1", "assert x == 1", "assert 1 == 1 == 1", "assert 1 < 2 < 3", "assert (1 == 1", "assert 1 == 1)", "let x = 1\nlet x = 2", "secret me\nassert me == 1", "secret if\nassert 1 == 1",
        "member 5", "list a\nlist b\nassert 1 == 1", "assert 1 + (1 == 1) == 2", "assert not 5", "output 5 = 5", "output x = 1 == 1", "mark 1 == 1", "assert foo(1) == 1", "assert hash() == 1", "assert if(1, 2, 3) == 1", "assert card(1) == 1",
        "assert 99999999999999999999999 == 1", "assert 1a == 1", "assert 'x == 1", "input x \"a", "assert 1 == 1 § 2", "assert 1 == 1\u{7}", "élan = 5", "5", "let x\nassert 1 == 1", &long, &deep, &nots, &minus, &"assert 1 == 1\n".repeat(500)] {
        assert!(Lang::parse(s).is_err(), "{}", &s.chars().take(60).collect::<String>());
    }
    // randomly corrupted programs: whatever happens, no crash
    let mut x = 7u64;
    let mut ok = 0;
    for _ in 0..20000 {
        let mut b: Vec<char> = AGE.chars().collect();
        for _ in 0..3 {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let (i, c) = ((x >> 33) as usize % b.len(), "()+-*<>=!,'\"# \n01amz"[..].chars().nth((x >> 50) as usize % 20).unwrap());
            if x >> 63 == 0 { b[i] = c } else { b.remove(i); }
        }
        ok += Lang::parse(&b.into_iter().collect::<String>()).is_ok() as u32;
    }
    assert!(ok > 0 && ok < 20000);
    // comments and spaces do not change the identity, content does
    assert_eq!(lang(AGE).id(), lang(&format!("# remark\n\n{}  # remark", AGE.replace('\n', "\n   "))).id());
    assert_ne!(lang(AGE).id(), lang(MEMBER).id());
    assert_eq!(lang("assert '#' == '#' # x").text, "assert '#' == '#'");
}

/// The program's public inputs are laid out as `RUN` expects: relays approve a program written in this language as is.
#[test]
fn a_program_fits_the_network() {
    let k = keys(&setup(&lang("secret a\npublic b\nassert a * a == b\noutput y = a + 1\nmark me")).unwrap()).unwrap();
    let mut c = with("secret a\npublic b\nassert a * a == b\noutput y = a + 1\nmark me", &[("a", 7), ("me", 5)], &[49]);
    c.x.until = 9;
    let c = c.solve(&[]).unwrap();
    let proof = prove(&k, c.clone()).unwrap();
    let x = run::Claimed { program: run::id(&vk(&k)), until: 9, nul: c.x.marks.clone(), data: vec![77.into(), 3.into(), 49.into(), 8.into()], once: vec![] };
    assert!(run::verify(&vk(&k), &x.public(), &proof));
    assert!(!run::verify(&vk(&k), &run::Claimed { until: 8, ..x.clone() }.public(), &proof));
    for i in 0..4 { let mut y = x.clone(); y.data[i] += Fr::from(1); assert!(!run::verify(&vk(&k), &y.public(), &proof), "{i}"); }
}

/// `unbanned`: the owner of a banned visit cannot make a proof, others can; changing the list does not help.
#[test]
fn a_banned_visitor_cannot_prove_otherwise() {
    const P: &str = "secret born\npublic limit\nlist u\nmember card(id(me), born)\nassert born <= limit\nunbanned\nmark me\nmark 1";
    let leaves = [card(id(5.into()), &[1990]), card(id(6.into()), &[1991])];
    let person = |sk: u64, born| { let mut c = with(P, &[("born", born), ("me", sk)], &[2008, 0]); c.x.bans = Bans::new(&[]).unwrap(); c };
    let hit = |s: u64| (Fr::from(s), mark(5.into(), s.into(), 0));
    let other = |s: u64, i: u64| (Fr::from(s), mark(Fr::from(1000 + i), s.into(), 0));
    // a single ban; a ban in the last scope and last place of a full list
    let full: Vec<_> = (0..63).map(|i| other(100 + i % 7, i)).chain([hit(200)]).collect();
    for list in [vec![hit(9)], vec![other(9, 1), hit(9), other(8, 2)], full.clone()] {
        let b = Bans::new(&list).unwrap();
        assert!(b.holds(5.into()) && !b.holds(6.into()));
        for (sk, born, ok) in [(5, 1990, false), (6, 1991, true)] {
            let mut honest = person(sk, born);
            honest.x.bans = b.clone();
            assert_eq!(honest.solve(&leaves).is_ok(), ok);
            // a cheating client skips the check and goes straight to the circuit
            let mut c = person(sk, born).solve(&leaves).unwrap();
            assert!(holds(&c, &c.public()));
            c.x.public[1] = b.digest();
            assert!(!holds(&c, &c.public()), "an empty list instead of the one the site asked for");
            c.x.bans = b.clone();
            assert_eq!(holds(&c, &c.public()), ok);
        }
    }
    // limits: 65 marks, 9 scopes, or a mark without scope or equal to zero cannot enter the list
    assert!(Bans::new(&full).is_some() && Bans::new(&[full, vec![other(100, 99)]].concat()).is_none());
    assert!(Bans::new(&(1..=8).map(hit).collect::<Vec<_>>()).is_some() && Bans::new(&(1..=9).map(hit).collect::<Vec<_>>()).is_none());
    assert!(Bans::new(&[(0.into(), 5.into())]).is_none() && Bans::new(&[(5.into(), 0.into())]).is_none());
    // if `me` were not tied to the list, a banned person would write another number
    for bad in ["unbanned\nmark me", "secret k\nlist u\nmember card(k, 1)\nunbanned\nmark me", "secret k\nlist u\nmember card(id(k), 1)\nunbanned", "list u\nmember hash(id(me), 1)\nunbanned", "list u\nmember card(id(me), 1)\nunbanned\nunbanned", "list u\nmember card(id(me), 1)\nunbanned 3"] { assert!(Lang::parse(bad).is_err(), "{bad}"); }
    for (p, yes) in [("mark me", true), ("mark 1\nmark me", false), ("mark hash(me)", false), ("assert 1 == 1", false)] { assert_eq!(lang(p).bannable(), yes, "{p}"); }
}

/// Division, remainder, minimum, maximum: the right result can be proven and no other can.
#[test]
fn division_has_exactly_one_answer() {
    let m = u64::MAX;
    for (a, b) in [(0, 1), (7, 2), (6, 3), (2, 7), (m, 1), (m, m), (m, 2), (m - 1, m), (1 << 63, 3)] {
        let c = with("secret a\nsecret b\noutput q = div(a, b)\noutput r = mod(a, b)\noutput k = min(a, b)\noutput n = max(a, b)", &[("a", a), ("b", b)], &[]).solve(&[]).unwrap();
        assert_eq!(c.x.outs, [a / b, a % b, a.min(b), a.max(b)].map(Fr::from), "{a} {b}");
        assert!(holds(&c, &c.public()));
        let p = c.public();
        for i in p.len() - 4..p.len() { for d in [Fr::from(1), -Fr::from(1), Fr::from(b)] { let mut p = p.clone(); p[i] += d; assert!(!holds(&c, &p), "{a} {b} {i}"); } }
    }
    // division by zero, and values above 2^64 or below zero: no crash and no proof; even in the branch not taken
    let bad = |p: &str, a, b| with(&format!("secret a\nsecret b\noutput y = {p}"), &[("a", a), ("b", b)], &[]).solve(&[]).is_err();
    for p in ["div(a, b)", "mod(a, b)", "if(b == 0, 0, div(a, b))"] { assert!(bad(p, 5, 0) && bad(p, 0, 0) && !bad(p, 5, 1), "{p}"); }
    for p in ["div(a + 1, b)", "div(b, a + 1)", "mod(b - a, 3)", "min(a + 1, b)", "max(b - a, b)"] { assert!(bad(p, m, 1), "{p}"); }
    // a nonzero divisor could also be divided by inverting in the field: 7 / 2 is not a fractional field element
    assert!(yes("div(7, a) == b", 2, 3) && !yes("div(7, a) * a == 7", 2, 0));
    // in old programs these names may be variables; `me` cannot be leaked by dividing either
    lang("secret min\nsecret mod\nassert min < mod");
    for p in ["output y = mod(me, 2)", "output y = min(me, 5)", "assert div(1) == 1", "assert max(1, 2, 3) == 3"] { assert!(Lang::parse(p).is_err(), "{p}"); }
}

/// A program can be tried before it is published, together with its list and notes.
#[test]
fn a_program_can_be_tried_before_it_is_published() {
    let go = |p: &str, v: &[(&str, u64)]| Circuit::trial(lang(p), v.iter().map(|(k, v)| (k.to_string(), Fr::from(*v))).collect());
    let c = go(AGE, &[("born", 1990), ("limit", 2008)]).unwrap();
    assert!(holds(&c, &c.public()));
    assert!(go(AGE, &[("born", 2010), ("limit", 2008)]).err().unwrap().contains("you do not meet the condition: assert born"));
    assert!(go(AGE, &[("born", 1990)]).err().unwrap().contains("missing value: limit"));
    assert!(go(AGE, &[("born", 1990), ("limit", 2008), ("x", 1)]).err().unwrap().contains("no such name: x"));
    // two notes with equal values are two separate notes
    let c = go("take a\ntake b\nsend a\ngive a + b", &[("a", 5), ("b", 5)]).unwrap();
    assert!(holds(&c, &c.public()));
    assert_eq!((c.given().unwrap()[0].vals[0], c.sent().unwrap()[0].vals[0]), (10.into(), 5.into()));
    for (p, v) in [("secret born\nlist u\nmember card(id(me), born)\nunbanned\nmark me", ("born", 1990)), ("input choice\ntally choice 3\nmark me", ("choice", 2))] { let c = go(p, &[v]).unwrap(); assert!(holds(&c, &c.public()), "{p}"); }
    assert!(go("input choice\ntally choice 3\nmark me", &[("choice", 4)]).is_err());
}

/// Loops, arrays and functions are only shorthand: they say the same as a program expanded by hand.
#[test]
fn loops_arrays_and_functions_expand_to_the_long_form() {
    let sol = [1u64, 2, 3, 4, 3, 4, 1, 2, 2, 1, 4, 3, 4, 3, 2, 1];
    let p = [1u64, 0, 0, 4, 0, 4, 1, 0, 0, 1, 4, 0, 4, 0, 0, 1];
    let text = include_str!("../examples/site/sudoku.zk");
    let l = lang(text);
    assert_eq!((l.publics.len(), l.inputs.len(), &l.publics[6][..], &l.inputs[6].1[..]), (16, 16, "p_2_3", "Cell (row, column) (2, 3)"));
    let run = |k: &[u64]| { let mut c = with(text, &[], &p); for (n, v) in l.inputs.iter().zip(k) { c.x.secret.insert(n.0.clone(), (*v).into()); } c };
    assert!(run(&sol).solve(&[]).is_ok() && holds(&run(&sol), &run(&sol).public()));
    // every single-cell change and every swap that breaks the rules is refused; the circuit agrees
    for i in 0..16 { for v in 0..6 { if v != sol[i] { let mut k = sol; k[i] = v; let c = run(&k); assert!(!holds(&c, &c.public()) && c.solve(&[]).is_err(), "{i} {v}"); } } }
    // only the box rule is broken: rows and columns are right
    let latin = [1u64, 2, 3, 4, 2, 1, 4, 3, 3, 4, 1, 2, 4, 3, 2, 1];
    let c = with(&text.replace("assert p[s][t] == 0 or p[s][t] == k[s][t]", "assert p[s][t] == p[s][t]"), &[], &p);
    let set = |mut c: Circuit, k: &[u64]| { for (n, v) in l.inputs.iter().zip(k) { c.x.secret.insert(n.0.clone(), (*v).into()); } c };
    assert!(set(c.clone(), &sol).solve(&[]).is_ok() && set(c, &latin).solve(&[]).err().unwrap().contains("2*s+1"));
    // an error names the loop values along with the line
    assert!(with("input a[3]\nfor i in 1..3: assert a[i] == i", &[("a_1", 1), ("a_2", 9), ("a_3", 3)], &[]).solve(&[]).err().unwrap().ends_with("(i=2)"));
    // a running sum, nested functions; the same size as the expanded form
    let short = "input a[3]\ndef two(x) = x + x\ndef four(x) = two(two(x))\nlet s[0] = 0\nfor i in 1..3: let s[i] = s[i-1] + four(a[i])\noutput total = s[3]\nassert s[3] < 100";
    let long = "input a_1\ninput a_2\ninput a_3\nlet s_0 = 0\nlet s_1 = s_0 + (a_1 + a_1 + (a_1 + a_1))\nlet s_2 = s_1 + (a_2 + a_2 + (a_2 + a_2))\nlet s_3 = s_2 + (a_3 + a_3 + (a_3 + a_3))\noutput total = s_3\nassert s_3 < 100";
    let [a, b] = [short, long].map(|t| with(t, &[("a_1", 1), ("a_2", 2), ("a_3", 5)], &[]));
    assert_eq!(a.size(), b.size());
    assert_eq!((a.solve(&[]).unwrap().x.outs, b.solve(&[]).unwrap().x.outs), (vec![32.into()], vec![32.into()]));
}
#[test]
fn a_loop_hides_nothing_from_the_visitor() {
    // every output in a loop is on the consent screen, in order
    let l = lang("secret s\nfor i in 1..2: output y[i] = s + i\noutput z = s");
    assert_eq!(l.outputs, ["y_1", "y_2", "z"]);
    assert_eq!(l.told(), ["y_1, from the line: for i in 1..2: output y[i] = s + i", "y_2, from the line: for i in 1..2: output y[i] = s + i", "z = s"]);
    // the identity cannot leak through functions and loops either
    for s in ["def f(x) = x + 1\noutput y = f(me)", "def f(x, y) = if(x == y, 1, 0)\nsecret s\noutput y = f(s, me)", "for i in 1..1: output y[i] = hash(me, i)", "let a[1] = me\nfor i in 1..1: output y[i] = a[i]"] {
        assert!(Lang::parse(s).unwrap_err().contains("derived from me"), "{s}");
    }
    // a loop that never runs, a function taking a name from outside, a program that overflows or grows forever
    let grow = format!("secret s\ndef f0(x) = x + x\n{}assert f20(s) == 1", (1..=20).map(|i| format!("def f{i}(x) = f{}(f{}(x))\n", i - 1, i - 1)).collect::<String>());
    for (s, why) in [("for i in 5..1: assert 1 == 2\nassert 1 == 1", "never runs"), ("secret s\ndef f(x) = x + s\nassert f(1) == 1", "only its own values"), ("def f(x) = x + me\nassert f(1) == 1", "only its own values"),
        (&grow, "too long"), ("for i in 1..999, j in 1..999: assert 1 == 1", "too long"), ("input a[1000]", "an array can have at most"), ("input a[99][99]", "an array can have at most"), ("input a[0]", "an array can have at most"), ("input a[2]\nassert a[3] == 1", "undefined name: a_3"),
        ("input a[2]\nassert a[0-1] == 1", "index must be between 0 and 999"), ("secret s\ninput a[2]\nassert a[s] == 1", "a constant number"), ("secret i\nfor i in 1..2: assert 1 == 1", "this name is in use"), ("for i in 1..2, i in 1..2: assert 1 == 1", "expected a name"),
        ("for i in 1..2: input a[i]", "nothing can be defined"), ("for i in 1..2: let x = i", "this name is in use"), ("input a[2]\ninput a_1\nassert 1 == 1", "this name is in use"), ("def if(x) = x", "this name is in use"), ("def max(x) = x", "this name is in use"),
        ("def f(x, x) = x", "this name is in use"), ("def f(x) = x\ndef f(y) = y", "this name is in use"), ("def f(x) = f(x)\nassert f(1) == 1", "no such function"), ("def f(x) = x\nassert f(1, 2) == 1", "wrong number of values"), ("def f(x) = x\nassert f(1)", "needs a condition"),
        ("for i in 1..99999999999999999: assert 1 == 1", "must be between"), ("input a[4]\nassert a[9999999999*9999999999] == 1", "too large"), ("for i 1..2: assert 1 == 1", "a loop is written like"), ("for i in 1..2 assert 1 == 1", "expected")] {
        let e = Lang::parse(s).map(|l| l.text).unwrap_err();
        assert!(e.contains(why), "{}: {e}", s.chars().take(60).collect::<String>());
    }
    // `for`, `in` and `def` may be names in old programs
    lang("secret in\nlet def = in\nlet for = def\nassert for == in");
    // an array given as a whole
    let l = lang("public p[3]\npublic q\nassert p[1] == q");
    let g = |v: &[&str]| l.spread(&v.iter().enumerate().map(|(i, k)| (k.to_string(), i)).collect());
    let m = g(&["p#0", "p#1", "p#2", "q"]).unwrap();
    assert_eq!((m["p_1"], m["p_3"], m["q"], m.len()), (0, 2, 3, 4));
    for bad in [&["p#0", "p#1"][..], &["p#0", "p#1", "p#2", "p#3"], &["p#0", "p#1", "p#2", "p_1"], &["x#0"]] { assert!(g(bad).is_err(), "{bad:?}"); }
}
/// Randomly corrupted programs with loops do not crash either.
#[test]
fn broken_loops_do_not_crash() {
    let (mut x, mut ok) = (11u64, 0);
    let base: Vec<char> = include_str!("../examples/site/sudoku.zk").chars().collect();
    for _ in 0..3000 {
        let mut b = base.clone();
        for _ in 0..2 {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let (i, c) = ((x >> 33) as usize % b.len(), "()[]+-*.:,=# \n019sta"[..].chars().nth((x >> 50) as usize % 20).unwrap());
            if x >> 63 == 0 { b[i] = c } else { b.remove(i); }
        }
        ok += Lang::parse(&b.into_iter().collect::<String>()).is_ok() as u32;
    }
    assert!(ok > 0 && ok < 3000, "{ok}");
}

/// Public values that do not fit in the chain are bound through a single hash; a cheating client cannot pass a proof made for other values.
#[test]
fn many_public_values_are_bound_by_one_digest() {
    let nums = |s: &str| s.split(',').map(|x| x.parse().unwrap()).collect::<Vec<u64>>();
    let p = nums("0,0,0,0,0,1,6,7,8,0,0,0,8,6,7,4,0,5,0,0,0,0,0,0,9,0,0,0,7,5,0,2,0,0,0,1,4,0,0,0,0,9,0,0,7,0,0,8,0,0,6,0,0,0,0,0,0,0,0,0,1,2,4,5,6,0,4,0,0,0,0,0,0,0,0,0,7,0,0,0,0");
    let sol = nums("3,5,4,2,9,1,6,7,8,1,2,9,8,6,7,4,3,5,7,8,6,5,4,3,9,1,2,6,7,5,3,2,4,8,9,1,4,3,2,1,8,9,5,6,7,9,1,8,7,5,6,2,4,3,8,9,7,6,3,5,1,2,4,5,6,3,4,1,2,7,8,9,2,4,1,9,7,8,3,5,6");
    let text = include_str!("../examples/site/sudoku9.zk");
    let l = lang(text);
    let run = |k: &[u64], p: &[u64]| { let mut c = with(text, &[], p); for (n, v) in l.inputs.iter().zip(k) { c.x.secret.insert(n.0.clone(), (*v).into()); } c };
    let c = run(&sol, &p).solve(&[]).unwrap();
    let ok = c.public();
    assert!(l.wide && ok.len() == 4 && holds(&c, &ok));
    // this is the puzzle on the example page
    assert!(include_str!("../examples/site/.zkp").contains(&format!("sudoku9.zk p={}", p.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","))));
    // the hash depends on every value and its order: a proof for another puzzle does not pass for this one
    for i in 0..81 {
        let mut q = p.clone();
        q[i] = if p[i] == 0 { sol[i] } else { 0 };
        let mine = public(&l, 0, &[], &[], 77.into(), 3.into(), 0.into(), &q.iter().map(|v| Fr::from(*v)).collect::<Vec<_>>(), &[]);
        assert!(mine != ok && mine.len() == 4);
        if i % 9 == 0 { assert!(!holds(&c, &mine), "{i}"); }
    }
    // each rule also works on its own: clue, row and column, box
    for (a, b) in [(0, 1), (0, 9), (0, 10), (40, 41), (80, 60)] { let mut k = sol.clone(); k.swap(a, b); assert!(run(&k, &p).solve(&[]).is_err() && !holds(&run(&k, &p), &ok), "{a} {b}"); }
    let latin: Vec<u64> = (0..81).map(|i| (i / 9 + i % 9) % 9 + 1).collect();
    assert!(run(&latin, &[0; 81]).solve(&[]).err().unwrap().contains("3*u+a"));
    // no circuit is built with a missing value
    let mut few = c.clone(); few.x.public.pop();
    assert!(!holds(&few, &ok));
    // the limit: a program that fits carries its values one by one as before
    let of = |n: usize, more: &str| Lang::parse(&format!("public p[{n}]\nassert p[1] == 1\n{more}"));
    for (n, more, wide, len) in [(29, "", false, 32), (30, "", true, 4), (28, "output y = 1", false, 32), (29, "output y = 1", true, 5), (256, "", true, 4)] {
        let l = of(n, more).unwrap();
        assert_eq!((l.wide, Circuit::empty(l).public().len()), (wide, len), "{n} {more}");
    }
    assert!(of(257, "").is_err());
    // together with a list, bans and an output
    let t = "secret born\npublic w[40]\nlist u\nmember card(id(me), born)\nassert born <= w[40]\nunbanned\nmark me\noutput y = w[2]";
    let w: Vec<u64> = (1969..2009).chain([0]).collect();
    let leaves = [card(id(5.into()), &[1990]), card(id(6.into()), &[1991])];
    let mut c = with(t, &[("born", 1991), ("me", 6)], &w);
    c.x.bans = Bans::new(&[(9.into(), mark(5.into(), 9.into(), 0))]).unwrap();
    let c = c.solve(&leaves).unwrap();
    let ok = c.public();
    assert!(holds(&c, &ok) && *ok.last().unwrap() == 1970.into());
    for i in 1..ok.len() { if i != 3 { let mut b = ok.clone(); b[i] += Fr::from(1); assert!(!holds(&c, &b), "{i}"); } }
    // a real proof does not pass a verifier with other values
    let l = of(40, "").unwrap();
    let k = keys(&setup(&l).unwrap()).unwrap();
    let c = with(&l.text, &[], &(1..=40).collect::<Vec<_>>()).solve(&[]).unwrap();
    let (good, mut other) = (c.public(), c.clone());
    other.x.public[39] += Fr::from(1);
    let proof = prove(&k, c).unwrap();
    assert!(zkproto::run::verify(&vk(&k), &good, &proof) && !zkproto::run::verify(&vk(&k), &other.public(), &proof));
    // on the screen an array is one line and no value is missing
    let l = lang("public a\npublic p[2][2]\npublic b\nassert a == b");
    assert_eq!(l.shown(&[9, 1, 2, 3, 4, 8]), ["a = 9", "p = 1, 2, 3, 4", "b = 8"]);
}

/// `pick`: the element at a secret index. A cheating client cannot have another element read or point outside the array.
#[test]
fn a_secret_index_reads_exactly_one_element() {
    const P: &str = "public p[5]\nsecret i\nsecret v\nassert pick(p, i) == v";
    let p = [10, 20, 30, 40, 50];
    for i in 0..8u64 { for v in [0, 10, 20, 30, 40, 50, 60] {
        let c = with(P, &[("i", i), ("v", v)], &p);
        let want = (1..=5).contains(&i) && v == p[i.max(1) as usize - 1];
        assert_eq!((c.clone().solve(&[]).is_ok(), holds(&c, &c.public())), (want, want), "{i} {v}");
    } }
    // negative and very large indices; a constant index follows the same rule
    let mut c = with(P, &[("v", 10)], &p);
    c.x.secret.insert("i".into(), -Fr::from(1));
    assert!(c.solve(&[]).is_err());
    for (e, ok) in [("pick(p, 2) == 20", true), ("pick(p, 0) == 0", false), ("pick(p, 6) == 0", false), ("sum(p) == 150", true), ("sum(p) == 151", false), ("pick(p, pick(q, 2)) == 30", true)] {
        let c = with(&format!("public p[5]\nlet q[1] = 1\nlet q[2] = 3\nassert {e}"), &[], &p);
        assert_eq!((c.clone().solve(&[]).is_ok(), holds(&c, &c.public())), (ok, ok), "{e}");
    }
    // two dimensions: row and column are tested separately; reading a row on its own
    for (i, j) in (0..5).flat_map(|i| (0..5).map(move |j| (i, j))) {
        let c = with("public p[2][3]\nsecret i\nsecret j\noutput y = pick(p, i, j)", &[("i", i), ("j", j)], &[1, 2, 3, 4, 5, 6]);
        let got = c.solve(&[]).ok().map(|c| c.x.outs[0]);
        assert_eq!(got, ((1..=2).contains(&i) && (1..=3).contains(&j)).then(|| Fr::from(3 * (i.max(1) - 1) + j)), "{i} {j}");
    }
    let c = with("public p[2][3]\ndef get(t, i) = pick(t, i) * 10\nsecret j\noutput y = get(p[2], j)", &[("j", 3)], &[1, 2, 3, 4, 5, 6]);
    assert_eq!(c.solve(&[]).unwrap().x.outs, [60.into()]);
    // the shape of the circuit does not depend on the values
    assert_eq!(with(P, &[("i", 1)], &p).size(), with(P, &[("i", 9)], &p).size());
    for (s, why) in [("let a[1] = 1\nlet a[2] = me\nsecret i\noutput y = pick(a, i)", "derived from me"), ("let a[1] = 1\noutput y = pick(a, me)", "derived from me"), ("let a[1] = me\noutput y = sum(a)", "derived from me"),
        ("secret i\nassert pick(i, 1) == 1", "no such array"), ("public p[2]\nassert pick(p, 1, 1) == 1", "no such array"), ("public p[2][2]\nassert pick(p, 1) == 1", "no such array"), ("public p[2]\nassert pick(p + 1, 1) == 1", "the name of an array"),
        ("let a_1_1 = 1\nlet a_2_1 = 1\nlet a_2_2 = 1\nassert pick(a, 1, 1) == 1", "no such array"), ("input p[257]\nassert sum(p) == 1", "at most 256"), ("public p[2]\nassert pick(p, 1 == 1) == 1", "got a condition"), ("public p[2]\nassert pick(p) == 1", "wrong number of values")] {
        let e = Lang::parse(s).map(|l| l.text).unwrap_err();
        assert!(e.contains(why), "{s}: {e}");
    }
    // old programs that defined functions and values with these names stay the same
    let c = with("secret pick\ndef sum(a, b) = a + b\noutput y = sum(pick, 1)", &[("pick", 4)], &[]);
    assert_eq!(c.solve(&[]).unwrap().x.outs, [5.into()]);
}
/// The maze example: only a path that crosses no wall and reaches the exit passes.
#[test]
fn a_maze_can_be_solved_without_showing_the_way() {
    let nums = |s: &str| s.split(',').map(|x| x.parse().unwrap()).collect::<Vec<u64>>();
    let (d, way) = (nums("1,1,1,1,1,1,1,1,1,1,1,1,0,1,0,0,0,1,0,0,0,1,1,0,1,0,1,0,1,0,1,1,1,1,0,0,0,1,0,1,0,0,0,1,1,1,1,1,1,0,1,0,1,0,1,1,0,0,0,1,0,1,0,1,0,1,1,0,1,1,1,0,1,1,1,0,1,1,0,1,0,0,0,1,0,0,0,1,1,0,1,0,1,1,1,0,1,0,1,1,0,0,0,0,0,0,0,1,0,1,1,1,1,1,1,1,1,1,1,1,1"), nums("2,2,4,4,1,1,4,4,2,2,2,2,2,2,3,3,2,2,4,4,4,4,1,1,4,4,2,2,0,0,0,0"));
    let text = include_str!("../examples/site/maze.zk");
    let l = lang(text);
    assert!(include_str!("../examples/site/.zkp").contains(&format!("maze.zk d={}\n", d.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","))));
    let run = |w: &[u64]| { let mut c = with(text, &[], &d); for (n, v) in l.inputs.iter().zip(w) { c.x.secret.insert(n.0.clone(), (*v).into()); } c };
    // a reference that applies the same rules in plain code
    let valid = |w: &[u64]| { let (mut r, mut c) = (1i64, 1i64); for s in w { match s { 1 => r -= 1, 2 => r += 1, 3 => c -= 1, 4 => c += 1, _ => {} } if d[(r * 11 + c) as usize] != 0 { return false; } } (r, c) == (9, 9) };
    assert!(valid(&way) && run(&way).solve(&[]).is_ok());
    let mut good = 0;
    for i in 0..way.len() { for s in 0..5 {
        let mut w = way.clone();
        w[i] = s;
        let c = run(&w);
        assert_eq!((c.clone().solve(&[]).is_ok(), holds(&c, &c.public())), (valid(&w), valid(&w)), "{i} {s}");
        good += valid(&w) as u32;
    } }
    assert!(good >= way.len() as u32);
}

/// `times 3`: three different marks per person and scope, never a fourth; the number itself is secret.
#[test]
fn times_gives_a_fixed_number_of_marks() {
    let t = "mark me times 3";
    let at = |n: Fr, scope: u64| { let mut c = with(t, &[("me", 9)], &[]); c.x.scope = scope.into(); c.x.secret.insert(TURN.into(), n); c };
    let marks: Vec<Fr> = (1..=3u64).map(|n| { let c = at(n.into(), 77).solve(&[]).unwrap(); assert!(holds(&c, &c.public())); c.x.marks[0] }).collect();
    assert!(marks[0] != marks[1] && marks[1] != marks[2] && marks[0] != marks[2]);
    assert!(!marks.contains(&at(1u64.into(), 78).solve(&[]).unwrap().x.marks[0]));
    for n in [Fr::from(0u64), 4u64.into(), (1u64 << 40).into(), -Fr::from(1u64), Fr::from(2u64).inverse().unwrap()] {
        assert!(at(n, 77).solve(&[]).is_err());
        // a client that computes the mark of a fourth entry by itself cannot prove it
        let mut c = at(n, 77);
        c.x.marks = vec![mark(zkproto::zk::h(1102, &[9u64.into(), n]), 77.into(), 0)];
        assert!(!holds(&c, &c.public()));
    }
    let mut c = at(1u64.into(), 77); // the mark of one number does not fit another
    c.x.marks = vec![marks[1]];
    assert!(!holds(&c, &c.public()));
    c.x.marks = vec![marks[0]];
    assert!(holds(&c, &c.public()));
    assert!(lang("mark me").bannable() && !lang(t).bannable());
    assert_eq!((lang(t).turns, lang("let times = 2\nmark times").turns), (3, 0));
    for s in ["mark me times", "mark me times 1", "mark me times 1001", "mark me times x", "mark me times 3 4", "mark me times 2\nmark me times 3", "for i in 1..2: mark me times 3", "assert 1 == 1 times 3", "mark 1 == 1 times 3"] { assert!(Lang::parse(s).is_err(), "{s}"); }
}
