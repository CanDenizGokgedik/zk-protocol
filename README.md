# zkp:// - pages that ask for a proof, general ZK programs, anonymous payments

[![CI](https://github.com/CanDenizGokgedik/zk-protocol/actions/workflows/ci.yml/badge.svg)](https://github.com/CanDenizGokgedik/zk-protocol/actions/workflows/ci.yml)

**Version 0.110. Research prototype, not audited.** The payment circuits use a trusted setup with a fixed seed: anyone who reads the code can make
false payment proofs. Do not use it with real value or real personal data. The name is provisional.

`zkp://` is an experimental protocol in which a server or a network can ask for a *zero-knowledge proof* instead of a login. It has three layers:

| Layer | What it does | Needs relays? |
|---|---|---|
| **Pages** | You open a `zkp://` address. If the page has a condition, your client shows it, asks for consent and proves it. The condition is a few lines of `.zk` code | no |
| **Jobs (`RUN`)** | Anyone runs their own zero-knowledge program on a network of relays that do not trust each other: votes, sealed votes, private notes passed between jobs | yes, `n > 3f` |
| **Payments** | Anonymous payments accepted by a few nearby relays, without a blockchain or consensus. Double spends are covered by hidden collateral | yes, `n > 3f` |

## Documents
- [docs/PROTOCOL.md](docs/PROTOCOL.md): how each part works, its limits, and what it does not hide
- [docs/THEOREMS.md](docs/THEOREMS.md): the security statements and their proofs (reviewed only by their author)
- [docs/MEASUREMENTS.md](docs/MEASUREMENTS.md): all measurements and simulations, with their conditions
- [docs/RELATED.md](docs/RELATED.md): related work, what is claimed as new, and open work
- [PAPER.md](PAPER.md): working draft of a paper about the payment layer

## What is new here
Most parts are known techniques and are marked as such in the documents. The only candidate for novelty is a **combination** in the payment layer: the known bound `K` on
conflicting spends becomes a collateral requirement that is *proved but not shown*, for a zone of relays the payer picks. Conflicting spends are paid from it, nobody is identified,
and there is no consensus or common registry. We did not find this combination in our search. That is an observation within the limits of the search, not a claim to be first.
Our own estimate of its originality is 5/10. For someone who mainly wants anonymous payments without consensus, [PaxPay](docs/RELATED.md) is in most cases the better design.

## Quick start: a page that asks for a proof
You need Rust. The example starts a small library site, one member and a browser bridge, and prints an address to open in a browser:

    sh examples/site.sh

By hand (`cargo build`, then `target/debug/zkp`):

    zkp issuer library                                       # an issuer: signing key (secret) and an empty list
    zkp key alice.key                                        # a secret identity; prints the member number
    zkp enroll library <member number> 1990                  # the issuer adds a member whose birth year it has checked
    zkp serve site 127.0.0.1:7000 --issuer library/list.txt  # prints the address: zkp://<key>@127.0.0.1:7000/
    zkp browse 7070 --key alice.key --born 1990 --issuer library/list.txt     # browser bridge
    zkp get <address> --key alice.key --born 1990 --issuer library/list.txt   # command line: prints the condition and a consent
                                                             # code; call again with --allow <code> to show the proof
    zkp answers site                                         # counts the answers given to one-time pages
    zkp visits site                                          # one-time visits, by number
    zkp ban site 3                                           # keeps the owner of visit 3 away without learning who it is

Only `library/list.txt` is given out; `library/issuer.key` stays with the issuer. `zkp card me.card --key alice.key --born 1990 --issuer library`
stores the options, so that later commands need only `--card me.card`.

| Line in `site/.zkp` | Who can enter |
|---|---|
| `/a.html age 2008` | members born in 2008 or earlier |
| `/a.html member` | every member |
| `/a.html member 3 times daily` | every member, three times a day; the site cannot link the visits to each other |
| `/a.html prove rule.zk limit=5` | anyone who meets the condition in `rule.zk` |

Any line may end with `once` or `daily` (once per UTC day); in your own program write `mark me times 3` for more entries.

## Writing your own condition: the `.zk` language
No knowledge of circuits is needed. This is the poll of the example site, one secret vote per member ([poll.zk](examples/site/poll.zk)):

    secret born                              # a secret number from the card; the secret identity `me` always exists
    input choice "Which book? 1, 2 or 3"     # asked from the user
    list members                             # a list signed by the issuer
    member card(id(me), born)                # this record is in the list
    assert choice >= 1 and choice <= 3       # the condition
    output choice                            # goes to the site IN THE CLEAR
    mark me                                  # one-time mark

| Line | Meaning |
|---|---|
| `public x` | a public number set by whoever makes the rule (`x=5` in the `.zkp` line) |
| `let y = a * b + 1` | an intermediate value |
| `input k[9]`, `public p[4][4]` | arrays; `p[2][3]` is the same as `p_2_3` |
| `for i in 1..9: assert k[i] > 0` | repeats the line; loops nest: `for i in 1..4, j in i+1..4: ..` |
| `def f(a, b) = a * b + 1` | a function, expanded where it is used |
| `pick(p, i)`, `pick(q, i, j)` | the array element at a **secret** index, counted from 1 |
| `sum(p)` | the sum of an array |
| `mark me times 3` | up to 3 entries that cannot be linked to each other; pages only, with `once` or `daily` |
| `tally x 3` | seals a choice from 1 to 3; relay network only, and only the totals are opened |
| `give a, b` / `take x, y` | writes values into a hidden note / spends a note from an earlier job once |
| `send a, b` | like `give`, but to someone else's one-time address |
| `unbanned` | none of this person's earlier visits is on the site's ban list; pages only |
| expressions | `+ - *`, `== != < <= > >=`, `and or not`, `if(c, a, b)`, `hash(..)`, `id(x)`, `card(identity, value..)`, `div`, `mod`, `min`, `max`, `'text'` |

`zkp check rule.zk height=175 weight=70 limit=25` checks a program and tries it with values. More examples are in [examples/site](examples/site): a 4x4 and a 9x9 sudoku
(prove that you know the solution without showing it) and a maze (prove that you know the way out).

What the language guarantees: public values are bound to the proof; the author of a program cannot leave the scope out of a mark; no value derived from `me` can be an `output`.
**What it does not guarantee:** an `output` can reveal your other secrets (such as your birth year), and an `assert` leaks one fact by itself. The consent screen therefore shows
the program text, the public values and everything that is sent in the clear.

## Without a server: proofs by file

    zkp ask request age 2008 --name "Alice, about the flat" --issuer library   # the asker; also: member, or rule.zk name=number
    zkp reply request answer --key me.key --born 1990 --issuer library         # the answerer: sees the condition; --allow CODE writes the answer
    zkp verify request answer                                                  # the asker; with several answers it counts them

The answer is encrypted to the asker and bound to this one request. If the proving key was made jointly (`zkp setup`), `zkp publish` turns an answer into a certificate that
anyone can check with `zkp confirm`.

## Without trusting one server: a relay network

    zkp relay-key r0.key                                     # each relay operator makes a key
    zkp opener-key opener.key                                # the key of someone who may open jobs
    zkp net net.txt 1 <key0>@server0:7100 ... <key3>@server3:7100 --openers <opener>   # the same file for everyone; n > 3f
    zkp relay net.txt r0.key r0.log                          # never delete r0.log and r0.log.votes
    zkp job net.txt job poll.zk --name "Book 2027" --weeks 2 --issuer library/list.txt --opener opener.key [--setup k]
    zkp join net.txt job --key alice.key --born 1990 --issuer library/list.txt --with choice=2 --allow <code> > alice.txt
    zkp tally net.txt job --save certs                       # after closing: collects from the relays, checks and counts

With `tally choice 3` instead of `output choice` nobody can read a single vote, neither the relays nor the opener; only the totals are opened. See
[docs/PROTOCOL.md](docs/PROTOCOL.md#jobs-on-a-relay-network) for sealed votes, notes between jobs, joint setup and all limits.

## Private payments (`zkp cash`)
**Test money only.** The setup is insecure, so anyone who reads the code can mint. Five relay processes and three wallets, end to end, in about a minute:

    cargo build && sh examples/cash.sh

    zkp cash wallet alice --fund 1000            # a wallet (asks for a password); prints the account=commitment for the network file
    zkp cash key r0.key                          # each relay, on its own machine
    zkp cash net net.txt 1 <identity>@<server>:<port> .. --accounts <account=commitment>
    zkp cash relay net.txt r0.key log0
    zkp cash lock net.txt alice                  # collateral: eight rights of 1, 2, 4 .. 128 units
    zkp cash bill net.txt bob                    # a one-time request; give it to alice
    zkp cash pay net.txt alice <request> 20 cert # give cert to bob privately; the change returns to alice
    zkp cash take net.txt bob cert               # checks it; if it succeeds, the payment is final
    zkp cash collect net.txt bob                 # moves it to the account, opening one if needed (burns 4 units)

## Tests and tools

    cargo test -- --test-threads=4               # circuits, protocol, attacks, restarts, backups, command line
    cargo test --test hostile                    # only malformed messages, damaged files, lying relays and sites
    cargo run --release                          # 12 cities, 12 TCP relays, latency estimated from distance
    cargo run --example apps                     # anonymous vote, and an age proof without the birth year
    cargo run --release --example bench          # isolated proving times
    python3 tools/model.py                       # checks Theorem 1 over all vote distributions for small networks
    python3 tools/count.py                       # sealed count: two sets can never both be locked
    python3 tools/prune.py                       # the rule for deleting old records
    python3 tools/witness.py                     # how many rolled-back relays strict mode survives

[Every push](.github/workflows/ci.yml) runs all test suites, the four checks above and the linter on Linux with stable Rust.

The other scripts in `tools/` are privacy and latency simulations and need `numpy`; each one explains itself at the top.

During development, protections were removed or broken one at a time to see whether a test notices; [docs/PROTOCOL.md](docs/PROTOCOL.md#how-it-was-tested) says how that went.
This is not a substitute for review: nobody but the author has checked the proofs, the circuits or the cryptographic code, and nothing has been measured on a real network.

## License

[Apache License 2.0](LICENSE). See also [CONTRIBUTING.md](CONTRIBUTING.md) and [SECURITY.md](SECURITY.md).
