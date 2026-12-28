# Paying for Double Spends Instead of Punishing Them
### Anonymous k-spending with hidden collateral and no consensus

*Working draft, protocol v0.110. Not peer reviewed. No proof here has been checked by anyone but its author.
Passages marked **[OPEN]** must be resolved before submission.*

## Abstract
Without consensus, a payment accepted by fewer than a full Byzantine quorum can be spent more than once. The exact maximum, `k`, is known
(Bezerra and Kuznetsov, OPODIS 2023). What should happen after conflicting payments have been accepted was left to the application: expel the cheater, let recipients keep
the money and freeze the cheater's negative balance, roll back, or redistribute stake. All of these start from an accusation that names the cheater. We study a different answer for a setting in which
the spender must stay anonymous. The spender locks `k` times the payment value in advance and proves this in zero knowledge, without
revealing the amount, the account, or `k` itself at locking time. Every accepted copy is then already paid for. Nobody is identified, no recipient loses money, and an honest spender recovers
the surplus privately. We note that this amount of collateral is also necessary when no loss and no punishment are allowed. We describe a
prototype and report local measurements; we have not measured it on a real network.

## 1. What is and is not new
**Known, and used here:**
- The bound `floor((n-f)/(q-f))` on conflicting spends and its optimality: Bezerra and Kuznetsov [1], Theorems 6 and 16. They observe that if recipients keep conflicting payments, a cheater may spend its entire
  balance `k` times, that this seems unavoidable under asynchrony, and that extra assumptions may be needed for a better bound. Locking the collateral first is our way around this: it adds no timing assumption, but ties up `K` times the value.
- Collateral that covers a double spend, so that a recipient can accept at once: Snappy [2]; with privacy, Madhusudan et al. [3].
- Payments below a full quorum, completed later by a full one: fractional spending [4, 5]. StealthDust [12] keeps the quorum's members secret. It hides validators, not clients, prevents conflicts through validator state, and needs `n > 8f`.
- Anonymous payments without consensus, using full quorums: Zef [6] and PaxPay [11]. PaxPay also hides which account pays, which Zef does not, and needs no common list (Section 6.2).
- A customer choosing the group that approves: LDSP [7]. **[OPEN]** We have read only its slides.
- The threat of splitting users by giving each a different value, and remedies such as trusted proxies, several proxies, audited logs and gossip: discussed for public keys in an IETF draft [9].
  Voting at most once per position is the echo step of consistent broadcast.
- Hidden updatable account state: UACS [8]. Expiring nullifiers. **[OPEN]** Cite after reading ePrint 2025/2031.

**Claimed, to the best of our search:** the combination. An anonymous spender picks a zone of validators, the known `k` for that
zone becomes a collateral requirement that is *proved but not shown*, conflicting spends are settled from it without identifying anyone, and
finality returns the surplus without linking the refund to the spend. No chain or shared registry is used.

**A supporting mechanism, for which we make no priority claim:** Section 5.1 gets users to prove membership in common lists although honest relays hold the same certificates in different
orders. **[OPEN]** Our search for this was short: three queries, reading [9] in full and only part of [10]. The "Consistency-or-Die" paper (ePrint 2024/879) looks close and was not read.

**[OPEN]** Refs. [3] and [7], ePrint 2022/1520, ePrint 2024/025 and Bezerra's 2024 thesis may narrow this further. We could not obtain [7] in full, and automated access to the
two ePrint papers and the thesis was refused. They must be read by a person.

## 2. Model
There are `n > 3f` relays, at most `f` Byzantine, on an asynchronous network. Relays do not talk to each other. Users may be malicious and may
collude with faulty relays. A *zone* `Z` is a set of `s` relays, `s >= q`, chosen by the user from a public menu. With `2f < q <= n-f`:

| Event | Signatures required |
|---|---|
| Payment accepted by its recipient | `q` from `Z` |
| Payment final, or unused slot burned | `c(s) = max(q, s+f-q+1)` from `Z` |
| Account step (lock, refund, claim) | `n-f` from all relays |

Let `K(s) = max(1, floor((s-f)/(q-f)))`. This is the bound of [1] with the zone as the set of processes.

**Goals.** *Solvency:* accepted value never exceeds what spenders permanently lose. *Recipient safety:* a recipient holding `q` signatures is
paid, even if the spender cheated. *Anonymity:* relays and other users cannot tell which of two eligible reservations made a payment, whether or not the slot was spent twice.
Network addresses and timing are outside the model.

## 3. Construction
**Reserve.** A user holds a hidden balance inside a commitment. One account step locks `8*K(s)*w` and creates a reservation
`R = H(3, sk, rid, Z, w)` with eight slots of value `w`. The circuit computes `K(s)` from the hidden zone size, so relays see neither `Z`, `w`, nor the locked amount.
Two caveats: if all users draw from one public menu with equal `K`, then `K` is effectively public; and closing a reservation shows whether `K = 1`.

**Spend.** Slot `i` has the nullifier `nf = H(4, sk, R, i)`. The spender proves that some certified reservation contains it, reveals `Z`, and
binds the proof to the payment. An honest relay signs one payment per `nf`. The recipient accepts at `q` signatures and need not wait for anything else.

**Settle.** Reaching `c(s)` signatures makes a slot final. Unused slots are burned at the same threshold, always as a batch of eight values so
that their number stays hidden. A later account step closes the reservation and refunds `K-1` units for each final slot and `K` for each burned one. The marker
`sigma = H(5, sk, R)` prevents a second refund and cannot be linked to `R` by anyone without `sk`.

**Claim.** A recipient credits accepted payments to its own hidden balance. Each accepted copy is claimable, including conflicting ones.

**Pass.** A received payment can also be spent directly. The recipient fixes a zone `Z` with `K(Z) = 1` inside the secret of its invoice, unseen by the payer. Once the payment is in the shared list,
one proof shows that some listed payment belongs to the spender and is bound to `Z`, and reveals its marker `omega = H(13, sk, leaf)`. Relays in `Z` vote on `omega` as on a nullifier. No account step, collateral or expiry is involved,
and change is again such a payment. At most one copy gets `q` signatures because `K(Z) = 1`. A pass and a claim of the same payment exclude each other because `q` and `n-f` signatures share at least `q-f > f` relays.
Spending an owned object by quorum is known [6, 11]; we claim nothing new here.

## 4. Solvency
**Theorem 1.** If signatures are unforgeable, `H` is collision resistant and proofs are knowledge sound, the number of accepted payments per
slot is at most `K(s)` minus the units refunded for it.

*Sketch.* Let `t <= f` relays in `Z` be faulty.
1. *Upper bound [1].* Each accepted payment needs `q-t` honest signers, and these sets are disjoint. Hence there are at most `floor((s-t)/(q-t)) <= K(s)` payments.
2. *Final slot.* `c(s)` signatures for `x` and `q` for `x' != x` would need `(c-t)+(q-t) <= s-t`. But `c+q >= s+f+1 > s+t`. So there is one payment, and `K-1` units are refunded.
3. *Burned slot.* The same argument applies with a burn in place of `x`: no payment, and `K` units are refunded.
4. *Otherwise* nothing is refunded and (1) applies.
5. Two sets of `n-f` account signatures share an honest relay, which signs one step per account state and one per `sigma`. Hence a reservation is refunded once. ∎

Step 1 is due to [1]. Steps 2-5 are standard quorum intersection. We claim no new technique here.

**Proposition 2 (the collateral is necessary).** Consider a protocol in which (a) a recipient may accept after hearing only from any `q`
members of `Z`, (b) every accepted payment is honoured in full, (c) neither relays nor other users ever bear a loss, and (d) nothing is recovered from a cheater after the
fact. Suppose the spender can move all of its funds that are not locked for the slot. Then at least `K(s)*w` must be locked for a slot of value `w`.

*Sketch.* The case `K(s) = 1` is immediate. Otherwise `K(s)*(q-f) <= s-f`, so `Z` contains `K(s)` disjoint sets of `q-f` honest relays. Join each with the same `f`
faulty relays. As in [1, Thm. 16], messages between these groups can be delayed so that `K(s)` recipients each accept a different payment. The spender has already moved its other
funds. By (b), `K(s)*w` is owed, and by (c) and (d) only the locked amount can pay it. ∎

This is a short consequence of [1], but it says what giving up punishment costs. It does not apply to designs that drop (d) and identify the cheater, such as [3].

**Proposition 3 (the finality threshold is minimal).** If `c(s) > q`, refunding `K-1` units after only `c(s)-1` signatures is unsafe.

*Sketch.* Here `c-1 = s+f-q`. With all `f` faulty relays signing both sides, `x` needs `s-q` honest signers and `x'` needs `q-f`. These sum to `s-f`, so disjoint
sets exist and both `x` and `x'` are accepted. After the refund only one unit remains. ∎

**Proposition 4 (one large zone is the cheapest way to guarantee reach).** Suppose a user wants to be able to spend a slot of value `w` whenever *any* `q` of a given set of `s` relays
answer, and holds slots of value `w` in several zones with sizes `s_1, s_2, ...`, each with its own collateral. Then `sum K(s_i) >= K(s)`. A single zone of size `s` attains this.

*Proof.* Let `s >= q`. If `K(s) = 1`, one zone is needed and costs at least 1. Otherwise pick `K(s)` sets of `q` relays that share the same `f` relays and are otherwise disjoint. Each must lie inside some
zone. A zone containing `m >= 1` of them has at least `f + m(q-f)` members, so its `K` is at least `m`. Summing over zones gives the claim. ∎

The gap can be large if only `K = 1` zones are used: covering every 3 of 12 relays with zones of 4 takes at least 57 zones by the Schonheim bound, against `K = 5` for one zone.
`tools/travel.py` confirms the proposition by exhaustive search for 67 small `(s, q, f)`. Without the guarantee, the advantage mostly disappears (Section 6).

`tools/model.py` checks the bound, its tightness and this threshold exhaustively over 2591 parameter choices. With `c-1`, it finds a loss in all 1243 cases where `K > 1`.
The model treats one slot at a time and counts votes; it does not model the circuits or the account step.

## 5. Anonymity
**Theorem 4 (informal).** Let the adversary control all relays and all other users. For two honest reservations with the same `Z`, both certified, unburned and in the list used for the challenge, its
advantage in telling which one made a payment is at most `h * Adv_PRF(H) + m^2/|F|`, for `h` honest users and `m` honest messages. This assumes an honest Groth16 setup and a
shared list of certificates.

The proof replaces proofs by simulations and `H(., sk, ...)` by a random function; the full game and its exclusions are in `docs/THEOREMS.md` (Theorem 2 there). A slot spent
several times links those attempts to each other, but not to an account.

The same statement holds for *Pass*, with two unspent listed payments bound to the same `Z` in place of the reservations. The marker `omega` is a pseudorandom value on an input used once, even though the payer knows the leaf.
This needs a rule in the client: a payment inside an unfinished claim must not be passed. Our first implementation lacked it, which would have linked the pass to the account and could have locked the account. The crowd is
the set of users holding a spendable payment bound to `Z`, whose size nobody can observe.

### 5.1 A common list without consensus
Theorem 4 assumes that users prove membership in the same list. Without consensus there is no single list: honest relays receive certificates in different orders, and a malicious relay may
hand each user a different one and later recognise the user by its root. Each relay therefore publishes its own append-only list.

1. *One root per position.* A position is a pair (generation, length), with lengths on a sparse grid. A relay signs at most one root per publisher and position, and a list is usable with `n-f` signatures.
   Two different roots for one position would need a common honest signer, since `n-2f > f`.
2. *A common position.* The publisher must not choose the position, or it can still separate users by length. The client asks all relays for their latest position, waits for `n-f` answers, and takes the
   `(n-f)`-th most advanced, `H`. It only uses lists at exactly `H`. `H` lies between the least and the most advanced honest positions.
   Lengths on the sparse grid keep the number of roots small. Roots themselves are listed in a second list, so that a proof need not show which root it used. That list is published every four entries: on the sparse
   grid a new payment would have waited for growth proportional to the network's history, over 10,000 payments on average after 100,000 in our simulation.
   In a quiet network list lengths rarely reach the grid. Publishers therefore also publish at clock ticks, at whatever length the list has. Here the position is the tick, not the length: a relay signs one root per publisher
   and tick, so free lengths do not reopen the attack above. Clocks affect only which lists are usable, not solvency. This bounds the wait but does not enlarge a small crowd. Timing still helps an observer who sees when payments arrive and when they are
   spent. In a synthetic model with exact Bayesian guessing (100 payments per day in the zone, a victim who spends within minutes), hourly ticks alone let the observer guess correctly 18% of the time and daily ticks 1.0%; hourly ticks
   plus a random delay of up to 24 hours applied by all clients give 0.6% at about the same mean wait as daily ticks. The client library does not apply this delay itself. The delay helps even a small minority:
   with 5% of clients delaying, a delaying client is guessed 5.2% of the time against 17.7% for the others. Uncertainty grows along chains of passed payments (20 per day, hourly ticks, no delay: 35%, 13%, 4.9% for the first three hops), so
   the first spend is the weak point. This tracer ignores that each payment is spent at most once, so a stronger one exists.
   A merchant who recognises a returning customer is stronger: it knows its own leaf in each certificate, hence the customer's change leaf, and so may know both ends of a chain of passes. In the same kind of synthetic model (hourly ticks, no delay)
   such a merchant, colluding with all relays, correctly names one of the customer's purchases elsewhere 57% of the time at 20 passes per day in the zone and 24% at 100; a random delay of up to 24 hours applied by all clients lowers this to 6.6% and 1.4%.
   Passing hides which payment is spent, not when, so without such delays a small zone does not protect returning customers.
   Amounts add less. Relays never see them, and neither the payer nor the merchant learns the change, so colluding parties only obtain inequalities: a note is at least the sum of what was spent from it. In a synthetic model (log-normal amounts, 420 trials per cell, standard error at most 2.4 points)
   where all relays, merchants and payers collude, the first payment funding a purchase is found in 24% of cases instead of 21% without amounts (20 passes per day, no delay). For the most expensive tenth of purchases, which few notes can cover, it rises from 21% to 30%, and 0-24 h delays bring it down to 6.4%.
   Distinctive salaries, fixed-price subscriptions and real usage data were not studied.
   Our client therefore delays each received payment by a fixed, uniformly drawn time of up to 24 h before passing it on, unless the user explicitly skips the wait for that payment; the figures with delay assume that nobody skips it.
3. *No hollow lists.* A list is eligible if it contains the user's leaf and three quarters of the recent leaves of at least `f+1` other lists, at least one of which is honest.
   The client picks an eligible list at random.

**Proposition 5 (informal).** Consider users who query at the same time, can receive the same answers, and whose leaf is in every honest list. If all honest publishers are at the same position, seeing the chosen list
multiplies an observer's average guessing success by at most `1 + f/(n-f+1) < 1.5`. If they are at `h` positions, the factor is at most `h((n-f)/(n-2f) + f/(n-2f+1))`.

*Sketch.* The success ratio is at most the sum over `(j, H)` of `max_u P(j, H | u)`. In the first case `H` is fixed and all `n-f` honest lists are eligible, so an honest `j` contributes at most `1/(n-f)` and a malicious
one at most `1/(n-f+1)`. In the second case at least `n-2f` honest publishers have reached `H`; sum over the `h` positions. ∎

For `n = 12, f = 1` the factors are 1.08 when aligned and about 2.4 for `h = 2`. Both attacks, by old generation and by length, succeeded against earlier versions of our prototype and are now regression tests.
Honest lists may temporarily differ by more than a quarter during rapid growth; the client then waits. Network addresses and timing are outside this statement.

**The zone leaks.** `Z` is hidden while collateral is locked but visible when it is spent. If all users choose among the same `M` zones of equal `K`, an observer's success in
guessing the owner grows by at most a factor of `M`. This is the standard min-capacity bound. In our synthetic model (4000 users, 42 cities) a menu of four zones was about as fast as a free
choice, 58 ms mean in both cases, and reduced the anonymity set 4x rather than 14x.

## 6. Prototype
The prototype is written in Rust and uses Groth16 proofs and the Poseidon hash. Relays are real TCP servers in one process on an Apple M1. City-to-city latency is
**estimated from distance, not measured**. The machine was also running other work. This first table charges one round trip per request: it assumes connections that are already open.

| `n=12, f=1, q=3` | Collateral | Accept, mean / worst | Final, mean |
|---|---|---|---|
| Fixed committee of 4 | 1x | 93 / 184 ms | 93 ms |
| Menu of 4 zones, 4 relays each | 1x | 71 / 106 ms | 71 ms |
| Nearest 8 relays | 3x | 69 / 99 ms | 111 ms |
| All 12 relays | 5x | 68 / 97 ms | 156 ms |
| Whole network, 7 signatures | 1x | 117-119 / 157 ms | 117-119 ms |
| Whole network, `n-f` = 11 signatures | 1x | 157 / 185 ms | 157 ms |

The fair baseline is 7 signatures, `floor((n+f)/2)+1`, the smallest network-wide quorum that prevents double spending without collateral. Against it, the menu
lowers mean acceptance latency by about 40% in this table, and by 30-32% once connections and relay work are included (below). The menu was chosen for these twelve locations, which favours it. The 7-signature row comes from two later runs; means in the other rows moved by at most 4 ms, except finality for the nearest 8 (120 ms). Larger zones buy almost no speed here: 5x collateral saves 3 ms over the menu.

**Connection setup.** A request on a new encrypted connection takes three round trips: TCP, key exchange, request. We repeated the experiment with the real encrypted link, behind a proxy that emulates one-way delay and the TCP handshake.
Cells are the means of two runs, 24 payments each, in ms. The lossy path drops 1% of packets and adds jitter averaging 10% of the delay; these values were chosen, not measured.

| Accept, mean of each run | New connection | Pre-opened | New, lossy path | Pre-opened, lossy path |
|---|---|---|---|---|
| Fixed committee, 3 of 4 | 285 / 282 | 109 / 109 | 345 / 365 | 126 / 131 |
| Menu of 4 zones, 3 of 4 | 226 / 221 | 89 / 86 | 317 / 256 | 104 / 92 |
| Whole network, 7 of 12 | 338 / 336 | 127 / 127 | 384 / 380 | 139 / 138 |
| Whole network, 11 of 12 | 471 / 468 | 169 / 169 | 572 / 571 | 195 / 256 |
| Certificate sent, then leaf signed | 1258 / 1426 | 678 / 743 | 1797 / 1963 | 1028 / 997 |

Payments here use the list-free variant of Section 6.2. The older list-based spend, run once on the same day, gave the same acceptance times (88 ms for the menu, 127 ms for 7 of 12, pre-opened, clean path). The last row is the network and relay time
after which a received payment can be spent again: the certificate goes to all twelve relays, then two random ones sign its leaf. It leaves out proving, the random rest the wallet adds for privacy and, in the pre-opened columns, the time to open connections.

A client can open the connections while it computes the proof, or at any time before paying, since it already knows its zone. Each connection should carry one request, because reuse would link two requests. The relay then sees the time between connecting and paying.
The order of the schemes does not change. This remains an emulation on one busy machine, without bandwidth limits or congestion.

**When does `K > 1` pay off?** The fair rival at equal collateral is not one small zone but several `K = 1` zones in different places. We simulated 1500 users who appear in a random large city (synthetic
population, estimated latency). Both sides were optimised for each scenario, the small zones only heuristically. Cells show the share of users able to pay and the mean latency for those users.

| Relays reachable | 3x: one zone of 8 | 3x: three zones of 4 | 5x: one zone of 12 | 5x: five zones of 4 |
|---|---|---|---|---|
| All | 100%, 63 ms | 100%, 60 ms | 100%, 58 ms | 100%, 59 ms |
| 5 random relays down | 100%, 89 ms | 100%, 120 ms | 100%, 78 ms | 100%, 99 ms |
| Only the nearest 4 | 93.6%, 65 ms | 91.1%, 61 ms | 100%, 58 ms | 100%, 59 ms |
| Only the nearest 3 | 73.4%, 53 ms | 78.9%, 55 ms | 100%, 58 ms | 93.9%, 57 ms |

**On average, `K > 1` is not better.** Several small zones match it when the network is healthy, and they also provide more slots in total. Large zones help under heavy failures that are not known in advance, and
when the guarantee of Proposition 4 is wanted. More than `f` unreachable relays is outside the usual liveness assumption, so this is extra availability, not a requirement of the model.

| Operation | Constraints | Proving time (median) |
|---|---|---|
| Spend, prepared in advance | 9,470 | 193 ms, plus 161 ms to refresh the list root |
| Spend, list-free variant | 6,641 | 127 ms |
| Spend, at payment time | none | 0.015 ms (one signature) |
| Burn eight slots | 15,721 | 294 ms |
| Account step, `K = 1` / `K > 1` | 28,173 / 74,305 | 568 / 1466 ms |
| Claim up to eight payments | 72,003 | 1405 ms |

A relay verifies a spend in about 2.7 ms when measured alone.

**Relay throughput.** We drove one relay process over loopback TCP, with its log synced to disk, using 256 distinct spends and a fresh relay in each of six rounds. With the list-free spend it sustained 1520-1533 spends/s on an Apple M1 with 64 clients (two runs). The list-based spend, measured on the same day, sustained 800-843/s; it carries two proofs instead of one. Median latency was 8 ms with one client and 34-38 ms with 64. With Poisson arrivals at about half the maximum rate, the median was 16-17 ms and the 95th percentile 23 ms; at about 80% of it, 18-19 ms and 30-36 ms (two runs). Verification is the bottleneck: requests without a proof reached about 10,400/s. Each spend cost 2.9 ms of CPU (list-based: 5.0-5.2 ms). When its admission queue is non-empty, the relay (since v0.95) checks up to 16 waiting proofs in one randomised pairing equation, a standard technique, and falls back to individual checks if the equation fails. In three alternating pairs of runs with 64 clients this raised throughput from 1517-1528/s to 2045-2249/s and lowered the 99th percentile from 85-95 ms to 52-58 ms; a separate run over all client counts gave only 1510/s at 64 clients, which we cannot explain. After a failed batch the relay checks the next 16 proofs one by one, doubling this pause up to 256 while failures repeat. With payment certificates of which 0.1%, 1% and 5% carried stamped invalid proofs, throughput was 2846, 2225 and 1424/s, against 1307, 1428 and 1470/s without batching (one run each): about 5% of the load must be invalid to remove the gain. The other figures in this paragraph are without batching. The relay admits four verifications at once, by design, to keep capacity for other requests during a flood. Clients shared the machine with the relay, rounds lasted seconds at most, and no network delay was present. In a separate four-minute run, 16 connections sent 169,000 distinct valid certificates (about 700/s) while we sampled fresh spends: the median stayed at 8-12 ms and the slowest sample took 32 ms, while memory grew by about 2.3 KB per certificate that had not yet expired. A relay of the list-free variant needs neither the lists nor the certificate texts; without them, a second run of the same length (165,000 certificates) ended at 55 MB instead of 415 MB, with similar latency. Holders then have to redistribute their certificates themselves. In a further four-minute run with payment certificates and three epoch changes (76,000 certificates), compacting the log while running stalled writes for 10-23 ms; two isolated samples taken with the load paused needed 94 and 366 ms. An instrumented repeat found nine log syncs of 46-112 ms, which may account for the first; the second did not recur. The load generators shared the machine and were busy solving proof-of-work stamps, so the certificate rates in both long runs are not the relay's limit. Since v0.97 every log record carries a truncated hash chained over all earlier records, so a relay refuses to start from a corrupted log instead of silently changing a vote; this had no measurable effect on throughput and lengthened the stall during compaction to 35-42 ms. The hash cannot reveal a log that lost whole records from its end, or an old backup. In a test with separate processes, a relay restarted from a backup taken before it had approved a slot approved the same slot again for a different payment. Since v0.98 records are numbered, and each relay leaves its signed latest number with the others about once per second (voting relays do so since v0.99, counting their ballot box as well) (entrusting a counter to peers is a known remedy for rollback). On start it waits for `n-1-f` answers and stays silent if any shows its own signature on a larger number. Votes from roughly the last second before a crash remain unprotected, as does the case in which no answering relay held the latest number. An optional strict mode closes the first gap by releasing an answer only after `n-1-f` other relays have the number on disk. Writers and start-up responders then share at least `n-1-2f` relays, so a rollback is caught while malicious and simultaneously rolled-back relays together number at most `n-1-2f`. For `n = 3f+1` this is `f`, no more than the protocol already tolerates at one time; what is gained is that rollbacks at different times do not accumulate. On one machine the median latency for a single client rose from 4.8-4.9 to 12.8-14.6 ms, and a wide-area deployment would add a round trip. A relay that lost its log can fetch an encrypted copy from relays that chose to keep one. The keepers are not trusted: an altered copy does not decrypt, and an old one leaves the relay with a number below its own signature, so it stays silent. In all modes the safety theorem counts such a relay as faulty. These numbers cover spend messages only, not complete payments.

### 6.1 Comparison with Zef
We did not run Zef's code. We take its round structure from the paper [6] and compute network time only, with all cryptography on both sides counted as free, for the same twelve locations. This favours Zef,
which reports 142 ms to verify a two-coin creation request on one core of its own hardware; our relay needs about 3 ms per spend on ours. These two figures are from different machines and are not a comparison.

In Zef the payment is final after one round trip, when the sender can form the coin creation request; a second round trip gives the recipient a coin that can be spent. `Zef*` is our own variant, not in that paper:
it uses `floor((n+f)/2)+1` signatures, enough for safety when `n > 3f+1`.

| Mean, network only, `n = 12` | Ours: accept (menu of 4, `K = 1`) | Zef: final / coin | Zef*: final / coin |
|---|---|---|---|
| `f = 1` | 60 ms | 141 / 281 ms | 98 / 196 ms |
| `f = 2` | 81 ms | 131 / 262 ms | 106 / 211 ms |
| `f = 3` | 98 ms | 118 / 237 ms | 106 / 211 ms |

- **Accepting is faster here, but only for small `f`.** At `f = 3` the gain over `Zef*` is 8 ms. The menu was optimised for these locations.
- **Spending again takes a further step here.** In the list-based version the payment must first appear in the shared list: in simulation after about 250 further payments in the whole network on average and 510 at most, or about two publication
  intervals (for example 12 hours) if the network is quiet. The list-free variant replaces this wait with 0.7 s of network and relay time on open connections (table above). Zef's coin takes two round trips, 281 ms at `f = 1` with cryptography counted as free, so it remains faster for chained payments.
- **Zef needs no locked collateral,** and no expiring reservations. We need both for a first spend.
- **Different leaks.** Zef shows validators the account that holds each spent coin, but unlinks the new coins from it. We hide the spending account and show the zone.

This suggests our design fits best where many customers pay merchants who collect in batches.

### 6.2 Comparison with PaxPay
PaxPay [11] is the closest competitor on privacy, and in several respects the better design. We read its conference version, not its full version, and did not run its code.

| | PaxPay | Ours |
|---|---|---|
| Signatures to accept | `2f+1` of `3f+1`, all relays asked | `q` from a zone the payer picks |
| Conflicting payments | cannot both be accepted | can be; collateral covers them |
| Payer's account | hidden | hidden |
| Extra leak | none that we found | the zone; in the list-based version also the list position |
| How a coin is shown to be certified | its blind signature is verified inside the proof | list-free: a joint signature of `f+1` relays verified inside the proof; otherwise membership in a common list |
| Wait before spending a received coin | none, as we read it | list-free: about 0.7 s to spread the certificate and get the joint signature; otherwise until the list is published |
| Locked funds | none | `K` times the value, for a first spend |
| Proving time reported | 3080 ms on one core, 882 ms on six (Intel i7, 2.6 GHz) | 127 ms list-free, 193 ms plus 161 ms list-based (Apple M1, multi-threaded) |
| Throughput reported | 1200 tx/s with 16 cores per relay | about 1500 spends/s list-free, 800 list-based, on one M1 |

The last two rows come from different machines and measure different things: a PaxPay transfer is a complete payment, our spend is only its first step. They do not show which system is faster.

- **Verifying the signature inside the proof removes our weakest part.** The common list of Section 5.1, its wait and its position leak exist only in the version whose proofs do not verify certificates. PaxPay pays for this with a larger proof over a pairing-friendly curve cycle.
- **On the network, a PaxPay payment should cost one round trip to a full quorum,** the first figure in the Zef columns above, and as we read it the received coin is then spendable. Our remaining advantage is accepting from a small nearby zone: 60 against 141 ms at `f = 1`, or 98 ms with the smaller safe quorum, and only 8 ms over that quorum at `f = 3`.
- **What PaxPay does not address** is acceptance below a full quorum, and hence what to do about conflicting payments. That question, not anonymous payment as such, is the subject of this paper.

A combination looks natural: certificates verified inside the proof, with zones and hidden collateral. We have built it for every step of the payment protocol, and the prototype's wallet uses it. The acceptance and throughput measurements above use it as well; in the table of proving times only the row marked list-free does. In one run on the same machine a claim of eight payments took 0.89 s to prove instead of 1.70 s plus 0.20 s for the list root.
Any `f+1` relays that have seen a full certificate jointly sign its leaf with a two-nonce Schnorr multi-signature on a curve embedded in the proof field; at least one of them is honest. The client carries the messages, so relays still do not talk to each other.
The proof verifies this one signature and hides the signers. In one run (medians of 15, Apple M1), a spend proof has 6,641 constraints and takes 127 ms, against 9,470 plus 7,724 constraints and 428 ms for the two proofs of the list-based version. Verification takes 2.1 instead of 4.0 ms.
Relay keys are public inputs, so one setup serves every network, and their share of verification is computed once. This would remove the list, its wait, its position leak and Proposition 5, but not timing leaks.
A client must obtain the signature as soon as it holds the leaf: asking just before spending would link the two. A relay that stays silent or misbehaves is replaced, at most `n-f` times.
Requests for signatures must not reveal what the lists hid: a client asks for the padding leaves of a burn and for the filler leaf of an account step that opens no reservation, exactly as for real ones.

**Theorem 4' (informal).** In this variant the bound of Theorem 4 holds without a common list. The adversary also holds every relay's signing key and answers signature requests arbitrarily. The two challenged reservations
(or payments) need the same `Z` and a valid signature each, held by the client; orders that become infeasible in only one of the two worlds, for instance because the adversary refuses a signature, are excluded.

*Sketch.* Proofs are simulated and `H(., sk, ...)` is replaced as before. The client stores a signature only if the equation checked by the circuit holds, so no answer makes proving fail in one world only, and zero knowledge hides the signature,
its signers and the leaf. The ring is a public input fixed by the network. It remains that the *requests* are independent of the challenge: each names a leaf that is already public, chooses signers at random, and follows one rule.
Every new leaf, real or padding, is requested once at birth, and again until it is signed. ∎

Writing this proof exposed two violations of the rule in our code. A payment of exactly the slot's value produced no request for the (empty) change, so relays learned that the amount equalled the slot value; and padding whose signature had been refused was not
requested again as real leaves were, which would have revealed the number of spent slots. Both are fixed and are now regression tests. The proof has not been checked by anyone else.

Timing stays outside the theorem. Locking collateral shows the account, so a spend right after it can be linked. In a synthetic model with exact Bayesian guessing (20 locks per day in the zone, half of the users wanting to pay at once), such a user is assigned
probability 26.0% with no delay, 7.4% with a uniform random rest of up to 1 h, 1.6% with 6 h and 0.6% with 24 h. The wallet uses 6 h unless the user skips it.

## 7. Limitations
- **The benefit needs `f` well below `n/3`.** A `K = 1` zone needs at least `3f+1` relays, so at `f = (n-1)/3` the only zone is the whole network. In simulation (64 relays, synthetic population),
  a menu of four zones averages 43 ms at `f = 5`, against 89 ms for the smallest network-wide quorum that prevents double spending, `floor((n+f)/2)+1`. At `f = 16` it is 86 against 102 ms, and at `f = 21` there is no difference.
- A small `f` in a large network is a strong assumption, because all `f` faults may fall into the chosen zone.
- For average latency, `K = 1` zones are the better use of collateral. The case for `K > 1` rests on guaranteed reach (Proposition 4). With `K = 1` alone, much of this design reduces to anonymous spending in a user-chosen committee.
- Capital is locked for as long as a slot is neither final nor burned, and collateral not renewed within its lifetime (63 epochs) is lost.
- The comparisons with Zef and PaxPay are analytical; neither of them nor Snappy was run on our hardware. **[OPEN]**
- Groth16 needs a trusted setup. The prototype does not provide a safe one.
- Traffic analysis is not addressed by the protocol. The prototype can hide the client address from the relays that see a request, by tunnelling through one entry relay. The entry should lie outside the paying zone: an entry inside it finds only its own signature missing from the published certificate,
  and can attribute the payment to one of its clients. With `n = 3f+1` relays no outside relay exists. Timing correlation remains in every case.
- Relay storage still grows, but slowly. Spent nullifiers, certificates and list entries are deleted after a fixed number of epochs. Claim markers must be kept forever, because a payment never expires and its certificate could be submitted again.

## References
*Authors, titles, venues and DOIs of [1]-[6], [8] and [10]-[12] were checked against publisher, arXiv or university records found by web search. Page numbers should be checked once more at submission.*
1. J. P. Bezerra, P. Kuznetsov. A Tight Bound on Multiple Spending in Decentralized Cryptocurrencies. OPODIS 2023, LIPIcs 286, 31:1-31:19, 2024. doi 10.4230/LIPIcs.OPODIS.2023.31. Full version: How to Tame Multiple Spending in Decentralized Cryptocurrencies, arXiv 2205.14076;
   brief announcement at PODC 2022, 427-429. Theorems 6 and 16 of the OPODIS version are Theorems 3.6 and 5.1 of the arXiv version.
2. V. Mavroudis, K. Wüst, A. Dhar, K. Kostiainen, S. Capkun. Snappy: Fast On-chain Payments with Practical Collaterals. NDSS 2020; arXiv 2001.01278.
3. A. Madhusudan, M. Sedaghat, S. Tiwari, K. Cong, B. Preneel. Reusable, Instant and Private Payment Guarantees for Cryptocurrencies. ACISP 2023, LNCS 13915, 580-605. doi 10.1007/978-3-031-35486-1_25; ePrint 2022/872.
4. R. A. Bazzi, S. Tucci-Piergiovanni. Breaking the f+1 Barrier: Executing Payment Transactions in Parallel with Less than f+1 Validations. arXiv 2301.10149; brief announcement at PODC 2023, doi 10.1145/3583668.3594580.
5. R. A. Bazzi, S. Tucci-Piergiovanni. Fractional Payment Transactions: Executing Payment Transactions in Parallel with Less than f+1 Validations. arXiv 2405.05645, 2024.
6. M. Baudet, A. Sonnino, M. Kelkar, G. Danezis. Zef: Low-latency, Scalable, Private Payments. WPES 2023, 1-16. doi 10.1145/3603216.3624952; arXiv 2201.05671.
7. L. K. L. Ng, S. S. M. Chow, D. P. H. Wong, A. P. Y. Woo. LDSP: Shopping with Cryptocurrency Privately and Quickly under Leadership. ICDCS 2021, 261-271.
8. J. Blömer, J. Bobolz, D. Diemert, F. Eidens. Updatable Anonymous Credentials and Applications to Incentive Systems. ACM CCS 2019, 1671-1685. doi 10.1145/3319535.3354223; ePrint 2019/169.
9. A. Davidson, M. Finkel, M. Thomson, C. A. Wood. Key Consistency and Discovery. Internet-Draft draft-wood-key-consistency-03, 2022 (expired).
10. T. Albouy, E. Anceaume, D. Frey, M. Gestin, A. Rauch, M. Raynal, F. Taïani. Asynchronous BFT Asset Transfer: Quasi-Anonymous, Light, and Consensus-Free. arXiv 2405.18072, 2024 (preprint).
11. M. Brugeres, V. Languille, P. Kuznetsov, H. Zarfaoui. Fast, Private and Regulated Payments in Asynchronous Networks. AFT 2025, LIPIcs 354, article 3. doi 10.4230/LIPIcs.AFT.2025.3; ePrint 2025/098.
12. M. Perion, S. Tucci-Piergiovanni, R. A. Bazzi. StealthDust: Secret Quorums for Faster Fractional Spending. arXiv 2412.16648, 2024 (preprint).
