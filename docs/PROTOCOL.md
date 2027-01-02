# How it works, and what it does not protect
Version 0.110. The handshakes, the browser bridge, the language compiler, the joint setup and the signature arithmetic were written by hand and **have not been audited**.
Statements marked "Theorem" are in [THEOREMS.md](THEOREMS.md). Times are from [MEASUREMENTS.md](MEASUREMENTS.md): one Apple M1, usually few runs.

- [Pages](#pages)
- [The `.zk` language](#the-zk-language)
- [Proofs by file](#proofs-by-file)
- [Jobs on a relay network](#jobs-on-a-relay-network)
- [Joint setup](#joint-setup)
- [Payments](#payments)
- [The wallet: `zkp cash`](#the-wallet-zkp-cash)
- [Lists, signatures and timing](#lists-signatures-and-timing)
- [Protecting relays](#protecting-relays)
- [Relay storage and recovery](#relay-storage-and-recovery)
- [How it was tested](#how-it-was-tested)

## Pages
**Connection (`src/web.rs`).** The key in the address is the site's X25519 key; there is no certificate authority. Request, condition, proof and page are encrypted (X25519, HKDF, ChaCha20-Poly1305, in the pattern of Noise NK). The challenge `ask` is the hash of this
connection's handshake: a listener cannot replay a proof and a malicious site cannot carry it to another site. Paths are listed at start-up and matched exactly.

**No trusted setup is needed.** The site makes the proving key and sends it. Whoever makes a key can make false proofs, but here it could only fool itself. The opposite direction matters more: a malicious site could try to read secrets from a proof through a broken key.
The client therefore checks that `delta != 0` and verifies its own proof before sending it. The argument that this suffices is the author's own and was not reviewed. Removing the check let a key through that leaves `A` unblinded; a test covers this.

**Lists (`src/list.rs`).** A list carries the issuer's Ed25519 signature and a version. The leaf of a removed member becomes 0. A wallet refuses a list of another issuer, an older one, or a different one with the same version, so a site cannot single someone out with a small personal list.

**One-time pages.** The scope of a mark is the site key, the path and, if needed, the day. Both sides compute it, and marks cannot be linked between sites, pages or days. On unlimited pages the mark is always 0. The site writes the mark and the answer to disk before it sends the page: a crash does not give a second entry,
but if the connection drops in between, the entry is used up.

**A few entries instead of one (`mark me times 3`).** As with a newspaper that gives each reader three articles a day. The mark becomes `H(H(me, i), scope)`, where the circuit checks `1 <= i <= 3` and `i` stays secret. The site sees three unrelated marks: it can tell neither which entry of a person it is nor that two entries belong together. A fourth cannot be proved.
- The client keeps count in `IDENTITY.turns` and writes the number down *before* it sends the proof. An entry that was shown is never shown again, even if the connection breaks or the site says it could not record it; otherwise a site could pretend to fail and link two visits. The price is that such an entry is lost.
- The file holds hashes made with the secret identity, not site names, but its number of lines and the days can be seen. A damaged file is an error, not an empty count.
- *Limits.* If a card is used on two devices, or an old copy of the file comes back, an entry may be shown twice: the site refuses it and can link that attempt to the earlier visit. The network address and the time can link visits as on every page. The visits of such a page cannot be banned. *Novelty:* none; this is k-times anonymous authentication.

**Banning without knowing who (`unbanned`).** `zkp ban site N` puts the mark of visit `N` into `site/.zkp-bans`. Everyone who enters a page whose program says `unbanned` proves that none of the listed marks comes from their own `me`. The site learns neither who is banned nor who enters.
- The circuit recomputes the person's mark in every listed scope and shows that the product of all differences is not 0. At most 64 visits and 8 different pages/days. The membership program grows from 7,972 to 21,320 constraints.
- The program must contain `member card(id(me), ..)`, otherwise a banned person would invent another `me`. Only visits to `once`/`daily` pages whose first mark is `mark me` can be banned.
- *Probing.* A malicious site could put old visits on the list to test who comes. After the first hit the client writes `IDENTITY.banned` and gives that site no more `unbanned` proofs until the user runs `zkp forgive`. **The first hit still leaks:** if the site listed one visit and its owner comes, the site can link that visit to this connection.
  If you need full unlinkability, do not enter pages that ask for `unbanned`.
- The idea is known since BLAC; [SNARKBlock](https://eprint.iacr.org/2021/1577) supports much longer lists. (We read only search summaries of it.)

**Browser bridge (`src/gateway.rs`).** It listens on 127.0.0.1 only. No proof is made before the button is pressed, and if the condition does not hold there is no button and nothing goes to the site. The ticket in the address and the consent secret change at every start, so another web site cannot use the bridge.
zkp pages are shown in a sandbox without scripts, forms or frames.

**Guards (`src/guard.rs`).** If a site's entry log is lost or comes back from an old backup, everyone could enter again. With `--guards`, encrypted copies go to other machines, and a one-time page is served only after `n-1-F` guards have the entry on disk:

    zkp guard-key site                                     # the site's key towards the guards
    zkp relay-key guard.key                                # on each guard; prints its public key
    zkp net guards 0 SITE@server:7100 GUARD@other:7101     # the site comes first; the same file for everyone
    zkp guard guards guard.key copy                        # on the guard
    zkp serve site 0.0.0.0:7000 --guards guards            # on the site
    zkp restore-site site guards                           # if the log is lost; back up site/.zkp-key separately

Guards see the number and time of entries, not the page, the answer or the mark. They protect the site against accidents, not visitors against the site, which can delete its log on purpose. With one guard (`F=0`), one-time pages stop when it is down; three guards with `F=1` survive one failure.

**Limits of pages.** (a) The site sees your network address and the time. In a short list you may be guessed; the consent screen warns below 50 people. (b) A list leaf is a hash of the member number and the attributes: whoever knows your number and the list can find your birth year by trying. Give the number only to the issuer.
(c) An issuer can add members who do not exist, give one person two records, and, together with a site, prepare a personal signed list. (d) Cards can be lent. (e) A removed member can still enter sites that use an old list. (f) Every proof downloads the proving key (about 1.6 MB for a small program, 11 MB for a large one) and the whole
list (at most 16,384 people, 512 KB). The key is not cached, because the site would otherwise see that you had been there before. (g) A site serves 64 connections at once. When it is full, the address with the most connections loses its oldest waiting one, so silent connections from one address do not shut others out; an attacker with many addresses, or behind the same address as the visitor, still can. A visit ends after five minutes on both sides. (h) Answers are stored in order of arrival, so a site can match votes with times and addresses.

*Novelty:* none. Anonymous credentials, scoped marks, channel binding and circuit languages (Circom, Noir and others) are known.

## The `.zk` language
The reference table is in the [README](../README.md#writing-your-own-condition-the-zk-language). Details:

- **Loops, arrays, functions.** Loop bounds and indices in brackets must be known when the program is read. A sum is written `let s[i] = s[i-1] + k[i]`. If a condition fails, the error names the line and the loop values. A function sees only its own values. A loop that never runs is an error, because a condition would silently disappear.
  An expanded program has at most 12,000 parts and about 65,000 constraints. Arrays are given at once: `p=1,0,0,4,..`.
- **Many public values.** Up to 29 public values go into the proof directly. With more (up to 256) they are bound to one hash, and only the hash is a proof input. They are not hidden: the site, the job file and the consent screen still carry them. There are at most 32 `output`s.
- **`pick(p, i)`** reads at a secret index. One bit is kept per element: a bit whose index does not match must be 0, and the bits must add up to 1, so an index outside the array cannot be proved. An array has at most 256 elements and every read costs constraints proportional to its size. A program cannot *write* at a secret index.
- **`div` and `mod`** are integer operations. The circuit checks quotient, remainder and `remainder < divisor`. With a zero divisor no proof exists, and `if(b == 0, 0, div(a, b))` does not change that, because both branches are computed. Compared values must be below 2^64, otherwise no proof can be made.
- `not` and `or` cannot be used with `member`: *not* being in a list cannot be proved. Use `unbanned` to show that you are not banned.
- `zkp check` also tries programs with `member`, `take`, `unbanned` and `tally`, by making up an identity, a list and notes. Its answer means "if I were in the list with these values".

*Novelty:* none.

## Proofs by file
`src/letter.rs`. No site and no live connection: a request file and an answer file travel by any means (e-mail, USB).

- **An answer belongs to one request.** `ask` and the scope come from the hash of all bytes of the request file. If the program has a `mark`, one person's second answer to the same request is not counted; answers to different requests cannot be linked.
- **Answers are encrypted** to the X25519 key in the request with a fresh key per answer. If `request.secret` is stolen later, old answers can be read.
- **Whom does an answer convince?** If the asker made the key alone, only the asker, who could have made a false answer. If the key was made jointly, everyone: `zkp ask .. --setup FOLDER`, `zkp publish REQUEST ANSWER CERT`, `zkp confirm FOLDER REQUEST CERT`.
- **What a certificate says:** *one* person in the list met the condition and gave this answer to this request. It does not say that the holder is that person, when it was given, or that all answers were shown. An asker can hide answers it does not like; complete counts need the relay network.
- **Do not count on deniability.** The asker may show your answer to others.
- **A middleman is not stopped.** Someone may forward another person's request to you and pass off your answer as their own proof. The only defence is the `--name` on the consent screen, which is the asker's own claim.
- `give`, `send`, `take`, `tally` and `unbanned` are not available here.

*Novelty:* none; a combination of known parts.

## Jobs on a relay network
`src/run.rs`, `src/node.rs`, `src/ballot.rs`. A **program** is any Groth16 circuit over BN254, named by the hash of its verification key (`zkp://net/<hash>`). There is no registration; the key comes with the message. Public inputs are `[until, marks.., data..]` with at most 8 marks and 32 data values.
A relay verifies the proof, records the marks and signs the result without knowing what the circuit means. Anyone can check a certificate with `n-f` signatures using only the relay keys. No two different results are ever certified for the same mark (Theorem 5).

What it can do: any statement that is one-time or unmarked, such as votes, membership, age, coupons, the correctness of a computation. What it cannot do: state that everyone changes together (auctions, pools, shared counters). That needs ordering, that is, consensus.

A **job** is a `.zk` program opened on a network. Its identity is the hash of the network, program, key, last week, name, public values and list, and it is the scope of the marks. Changing anything invalidates certificates, and marks of two jobs cannot be linked.

**Collecting results.**
- *Relays cannot hide a vote.* At least `n-2f` honest relays signed a certified vote. If `n-f` relays answer, at least `n-3f >= 1` of them are among those. With fewer answers nothing is counted.
- *Missing signatures are completed.* The counter has the other relays sign a vote that reached at least `f+1` relays.
- *No interim results, no late votes.* Relays give results only after the last week ends. After closing, a new vote is accepted only with `f+1` relay signatures.
- *Limits.* Relays see votes before closing, and one malicious relay can leak interim results. Malicious relays working with a voter can bring out a half-finished vote after a count, so two counts may differ by such votes. Results are kept for 8 weeks. A certificate proves how its owner voted.
- **If a job is opened without `--setup`, whoever made the key can invent votes.** The consent screen says so.

**Sealed votes (`tally`, `src/seal.rs`, `src/tally.rs`).** The choice is encrypted to the relays' joint key; after closing only the totals are opened.

    zkp deal net.txt r0.key > p0                            # each relay makes its deal (once per network)
    zkp seal net.txt p0 p1 p2 p3                            # writes net.txt.seal, given out with the network file; then start the relays
    zkp job net.txt job sealed.zk --name "Book" --weeks 2 --setup k --issuer library/list.txt --opener opener.key
    zkp tally net.txt job --opener opener.key               # after closing the opener counts; after 7 days the next opener or relay can
    zkp tally net.txt job alice.txt                         # anyone with count.txt checks everything again and finds their own vote

- *No single vote can be opened.* Opening needs `n-f` relays, and an honest relay gives its share only for the set on which `n-f` relays are locked. Two sets cannot be locked (Theorem 7), so differences of totals cannot reveal a vote either.
- *The set cannot be made smaller.* A relay signs a preparation only if every vote in its own ballot box is in the set.
- *A seal cannot be moved to another job.* Each vote carries a second proof, without a trusted setup, bound to the whole result. Joint setup is mandatory.
- *Limits.* (a) **It does not prevent selling votes or coercion:** someone who gives away their identity or uses a modified client can still prove their vote. (b) `n-f` relays working together can read all votes. (c) Someone has to run the count. (d) With few voters, or if all choose the same, the totals show the votes.
  (e) At most 8 options, one choice per person. (f) With help from a malicious relay votes can be added after closing, but without seeing the result so far.
- *Novelty:* none. Exponential ElGamal with threshold opening is known since the 1990s; the agreement rule is the known prepare/lock rule of PBFT and Tendermint, used for one decision.

**Hidden notes between jobs (`give`, `take`, `send`).** A note given in one job is spent once in a later one, without showing whose it is. Example: a voter ([attend.zk](../examples/site/attend.zk)) later picks a prize ([prize.zk](../examples/site/prize.zk)) without linking it to the vote.

    zkp join net.txt poll --key alice.key .. --keep alice.note   # the note is stored before the answer is sent
    zkp job net.txt prize prize.zk --name "Prize" --weeks 1 --from poll --opener opener.key    # after the poll has closed
    zkp join net.txt prize --key alice.key --notes alice.note --with prize=2 --allow <code>

    zkp address bob.address --key bob.key                        # the recipient makes a one-time address and gives it to the sender privately
    zkp join net.txt transfer --key alice.key --notes a.note --keep a2.note --with amount=30 --to note1.. --sent sent.txt --allow <code> > cert.txt
    zkp receive net.txt transfer cert.txt sent.txt bob.address --key bob.key      # the recipient checks, then has bob.address.note

- The note list is built from certificates of the earlier job. A note is spent once across all jobs (Theorem 6). A relay marks a note only after the owner of the note's key has signed the result, so a malicious relay cannot burn it.
- A stolen note file is useless without the secret identity, but shows the values in it. A sender cannot take a sent note back or see it being spent.
- An address is for one note: two equal notes to one address are the same note and only one could be spent. `receive` refuses the second.
- `--live` gives out results the day after they arrive, so notes can be spent the next day. On a day with a single participant this does not hide them. It cannot be combined with `tally`.
- With `--from`, relays check the earlier job and its history and sign a summary, so job folders do not grow with the length of a chain.
- *Limits.* You are hidden among the notes in the list; the consent screen warns below 50. A note expires 52 weeks after its job closes. Sending a note to two jobs at once may burn it. The value of a note is only as trustworthy as the program that gave it. Whoever made the earlier key alone can invent notes.
- *Novelty:* none; known since Zerocash (2014).

**Hiding your address from relays (`src/link.rs`).** The client connects to one **entry** relay and talks to the others through it, encrypted end to end.

| | sees your network address | sees your answer |
|---|---|---|
| someone listening to the network | yes | no, and cannot tell acceptance from refusal by size |
| the entry relay | yes | no; it is never asked itself |
| the other relays | no | yes |

The entry does not approve, so `n-f` of the other `n-1` relays must answer: with `n = 4` all three others must be up. The client never falls back by itself; `--direct` skips the entry. *Not hidden:* an entry working with another relay, or someone watching the whole network, can match times. The idea is known from Tor and Oblivious HTTP.

**Filling up relays (`Permit`).** A ballot box holds 256 MB. If the network file has `opener` lines, only those keys can open jobs. The opener signs all fixed fields and the maximum number of answers; a relay checks the permit before the proof. For member lists the maximum is the number of members. A malicious opener can fill only its own share.
**Without `--openers` the protection is weak:** when the box is half full, relays ask for proof of work (18 to 22 bits). We estimate 43 core-minutes to fill the second half, and far less with a graphics card.

## Joint setup
`src/setup.rs`. Whoever makes a Groth16 key can keep its secret numbers and make false proofs. If several people make it, it is enough that **at least one person in each phase** forgets theirs.

    zkp setup k poll.zk            # the folder goes from hand to hand (about 10 MB)
    zkp contribute k alice         # everyone in turn; keep the printed receipt
    zkp setup-next k               # closes phase 1
    zkp contribute k alice         # everyone in turn once more
    zkp audit k <receipt> <receipt>

This is a small, circuit-specific version of the two-phase setup of Bowe, Gabizon and Miers (2017). Every contribution has a Schnorr proof and is bound to the transcript before it. The final key is checked against the program and the phase 1 points by random combinations; a wrong point gets through with probability about 2^-128.
With known secrets the result is bit for bit the key made by the library's own generator.
*Limits.* No random beacon is added after the last contributor. Nobody checks names: one person can appear under three. The person you trust should confirm that their receipt is in the transcript. Secrets are not written to disk, but erasing them from memory is not guaranteed.

## Payments
| Threshold | Value |
|---|---|
| Weak approval (a payment is accepted) | `q` signatures from the zone `Z`, `2f < q <= n-f` |
| Strong approval (account step) | `n-f` signatures from the whole network |
| Collateral factor | `K(s) = max(1, floor((s-f)/(q-f)))` for a zone of `s` relays |
| Finality and burning | `c(s) = max(q, s+f-q+1)` signatures from `Z` |

| Command | Approval | Purpose |
|---|---|---|
| `SPEND` | weak | spends a slot on an event anonymously. `Z` is visible, the account is hidden |
| `BURN` | finality | burns unused slots in one message; always 8 values, and how many are padding is hidden |
| `ROLL` | strong | one account step: optionally closes an old reservation and releases its collateral, optionally locks collateral for a new one with 8 slots. What was done, `Z`, `s`, the slot value `w` and the amounts are hidden |
| `CLAIM` | strong | moves up to 8 received payments to the balance and opens the account if needed; which ones and how many is hidden |
| `PASS` | weak, from the note's zone | pays someone else directly with a received payment; needs `K(Z) = 1` |
| `NONCE`, `SEAL` | - | `f+1` relays jointly sign a certified leaf, so that later proofs need no list |
| `RUN` | strong | a result of any program (above) |
| `SET`, `HEAD`, `CERT`, `PUBLISH`, `FEED` | - | common lists and spreading of certificates |

**A payment.** The recipient gives `x1 = H(12, sk, rho)`; the payer spends a slot on an event containing it. With `q` weak approvals the recipient treats the payment as final and **waits for nothing else**: by Theorem 1 every copy with `q` approvals is covered by the payer's collateral.
If the payer gives the same slot to `K` people, all of them are paid, by the payer. Cheating is not punished by revealing identity; it is just an expensive way to spend. The price is that a cheater cannot be banned.

**Prepared proofs.** The `SPEND` proof contains the hash of a one-time Ed25519 key instead of the event; the event is signed with that key. The proof is made in advance and only a signature remains at payment time. A relay cannot move a proof to another event.

**Hidden amounts and change.** A reservation has a hidden slot value `w` (`1 <= w <= 2^40`). `SPEND` shows only a commitment `V` to it. The payer splits the slot into two hidden parts, for the recipient and for itself, and proves that they are not negative and add up to `w`. The recipient learns its own amount, not the slot value or the change. Relays learn no amounts.
Slots can also have the values `w, 2w, .. 128w`: one spend can then use 128/255 of the collateral instead of 1/8. Larger amounts still need several spends, which can be linked to each other by time and zone.

**`ROLL`.** Opening, renewing, leaving and doing nothing are the same message. Locks and refunds are computed in the circuit from the hidden `s`. `sigma` prevents a second closing and is inside the relay signature; without that, a user could show the same step to different relays with different `sigma`s and close twice (a regression test covers this).

**`PASS`.** The recipient fixes `Z` inside the secret of its invoice, unseen by the payer. `omega = H(13, sk, leaf)` is voted on like a nullifier. At most one copy can get `q` approvals because `K(Z) = 1`, and a `PASS` and a `CLAIM` of the same note exclude each other because `q` and `n-f` approvals share more than `f` relays. `tools/model.py` tries this for 5,281 parameter choices.
Spending an owned object by quorum is known (Zef, FastPay).

**A new user** joins by receiving a payment. The first `CLAIM` opens the account and burns `fee` units; without a fee the same 8 units could open any number of accounts.

**Lifetime.** Collateral that is not renewed within 63 epochs is **lost** (about 14.5 months with weekly epochs). Received payments never expire. An interrupted account step can be proved again in a later epoch as long as the reservation being closed is alive; if that is missed too, the account is stuck.

**Progress.** An honest client needs to reach `n-f` honest relays eventually. It records every irreversible request before sending it and repeats the same message. A malicious client that signs two different steps locks itself out.

**Fees for `RUN` space.** Relays keep at most 1,048,576 marks for `RUN`. When half is used, a new result must carry a payment whose invoice is the hash of the result, so nobody can collect it and the units are burned. The right size of this fee was not studied.

## The wallet: `zkp cash`
**Test money only.**
- **Interruption.** The wallet is written to disk before any irreversible request. Repeat the same command after an interruption; the same request is not paid twice.
- **No lists.** `f+1` relays jointly sign a new reservation or payment, and the wallet uses the signature inside its proofs.
- **Waiting.** New collateral rests a random time of up to 6 hours, received money up to one day, because a spend right after an account step or a payment can be linked by time. `--hurry` skips this. In a network with little use no waiting time is enough.
- **Network address.** Commands go through one entry relay outside the zone. **With `n = 3f+1` (4 relays) there is no relay outside the zone** and the entry can link payments to its clients; hiding the address needs at least one more relay.
- **Several parts.** An amount that does not fit one source is paid from up to 8. This is not atomic: if the payer stops halfway, the parts already sent are gone. The parts can be linked by time.
- **Password.** Argon2id (64 MB, 3 passes) and XChaCha20-Poly1305. **A forgotten password cannot be recovered.** Old copies of the file open with the old password. Payment certificates are separate files and are not encrypted.
- *Limits.* Payer and recipient exchange the request and the certificate themselves. All wallets use one common zone (the first `3f+1` relays). Going back to an old copy of the wallet forgets spent rights. Power loss was not tested.

## Lists, signatures and timing
There are two ways to show that a leaf is certified; everyone in a network must use the same one.

1. **Common lists** (library only; Theorem 4). Relays publish their own append-only lists and the client picks one that is common enough. New leaves wait until lists are published; the list can leak a little.
2. **A signature inside the proof** (`src/attest.rs`, used by `zkp cash`; Theorem 2'). `f+1` relays that have seen a full certificate sign its leaf jointly with a two-nonce Schnorr multi-signature on Baby Jubjub; at least one is honest. The proof verifies this one signature and hides the leaf, the signature and the signers.
   The client carries the messages. A relay that is silent or wrong is replaced. The signature is requested when the leaf is born, not before spending, and also for padding. Relay keys are public inputs, so one setup serves every network. The signature code is not constant time.

**Fixed schedule.** `Client::beat` sends one full `CLAIM` and one `ROLL` at fixed intervals, empty if there is nothing to do. The number, time and shape of account messages then do not depend on activity. Offline days still leak over months; steps prepared in advance and sent by a custodian fill such gaps.

**Timing is outside the theorems.** Someone who sees when payments arrive and are spent can guess well in a quiet zone. The numbers are in [MEASUREMENTS.md](MEASUREMENTS.md#privacy-simulations).

## Protecting relays
- **Proof of work (`src/gate.rs`).** A relay does heavy work in half of its cores at most. When it is busy, requests need a stamp (18 to 22 bits of SHA-256) and are served in order of work. A stamp can be used once. This does not stop graphics cards.
- **Priority tokens (`src/token.rs`).** An account step earns 16 blind tokens. When a relay is busy, a request with a token goes ahead of all stamps. Relays cannot link a token to the account. Tokens show that the bearer made an account step in this or the previous epoch. New users are not protected by them. Known constructions: Privacy Pass, RFC 9497; the byte format is not compatible.
- **Batch verification (`src/batch.rs`).** Up to 16 waiting proofs are checked in one randomised equation; if it fails, each is checked alone.
- **Connections (`src/door.rs`).** At most 256 at once. A full relay drops the oldest idle connection of the address with the most connections. Against `r` new connections per second a client must send its request within about `256/r` seconds. Floods of bandwidth or from many addresses are not handled.

## Relay storage and recovery
**Theorem 1 needs relays not to forget their votes.** An approval is given only after the vote is on disk. After a disk error a relay approves nothing.
- **Damage (`src/chain.rs`).** Every record ends with a number and a short hash bound to all earlier records. A changed, removed, added or moved record is refused at start-up. The hash has no key, so it does not stop someone who rewrites the file on purpose.
- **Old backups (`src/witness.rs`).** Each relay leaves its signed latest number with the others about once per second. A relay that sees its own signature on a larger number goes silent (`409 LOG_BEHIND`). At start-up it waits for `n-1-f` answers. The last second before a crash is not covered.
- **`--strict`** gives an answer only after `n-1-f` others have the number on disk. Rollback is then caught as long as malicious and simultaneously rolled-back relays together are at most `n-1-2f` (`tools/witness.py`). Slower, and not the default.
- **`--copies` and `zkp restore NET KEY LOG`.** Relays keep encrypted copies of each other's logs. The keeper is not trusted: a changed copy does not open, and an old one leaves the relay silent. Without its key a relay cannot return.
- **Growth.** Old nullifiers, certificates and list entries are deleted; claim marks, leaves and account records stay forever and in memory. `Relay::tidy` shortens the log while the relay runs. A side file (`.tape`) speeds up opening and can be deleted at any time.
- *Not tested:* power loss on real hardware, a real network.

*Novelty* of everything in the last two sections: none.

## How it was tested
Unit, attack, restart and command-line tests are in `tests/`; several run separate relay processes. For most features the protections were also removed or broken one at a time, to see whether a test fails. Most were caught at once. Where one was missed, a test was usually added, and a few remaining checks turned out to be redundant.
Known gaps: one check against damage *during* compaction and one for a log that grows while being copied have no test, and the misses of v0.87 were fixed without repeating the experiment. These counts were made by the author on the author's own list of protections. They say something about the tests, not that the design is secure.
