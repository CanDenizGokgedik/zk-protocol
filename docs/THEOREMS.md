# Security statements and proofs
**None of these proofs has been checked by anyone but the author.** The same results in paper form are in [PAPER.md](../PAPER.md); its numbering differs.

Notation: `n` relays, at most `f` faulty, `n > 3f`, asynchronous network, users may be malicious. A zone `Z` has `s` relays, `d = q - f`, `2f < q <= n-f`,
`K(s) = max(1, floor((s-f)/(q-f)))` and `c(s) = max(q, s+f-q+1)`. `H` is Poseidon; its first input separates domains. `R = H(3,sk,rid,Z,w)`, `nf = H(4,sk,R,i)`, `sigma = H(5,sk,R)`.

## Theorem 1 (solvency)
If signatures cannot be forged, `H` is collision resistant and the proof system is knowledge sound, the number of different events accepted for a slot is at most `K(s)` minus the units refunded for it.
Total acceptance never exceeds what permanently leaves balances. No assumption about clocks or delays is made.

*Sketch.* Let `t <= f` relays in `Z` be faulty. `nf` is bound to `Z` through `R`, so a slot is spent in one zone only.
1. **Upper bound.** Each event needs at least `q-t` honest approvals from `Z` and an honest relay approves one event: at most `floor((s-t)/(q-t))` copies. For `s >= q` this does not decrease in `t`; at `t = f` it is `K(s)`.
2. **Finalised slot.** `c(s)` approvals for `x` and `q` for `x'` would need a common honest relay: `(c-t)+(q-t) > s-t`, because `c+q >= s+f+1 > s+t`. So there is one copy and `K-1` units are refunded.
3. **Burned slot.** A burn is a special event (`x = 0`) with `c(s)` approvals for the same `nf`; (2) applies. No copy, `K` units refunded.
4. **Otherwise** nothing is refunded and there are at most `K` copies.
5. An account step cannot fork and `R` is closed once: `sigma` is a function of `(sk, R)` and is inside the signature; an honest relay approves a `sigma` once, and two strong approvals share `n-2f > f` relays. ∎

`K(s) = 1` if and only if `c(s) = q`. The bound is tight. **It is not new:** Bezerra and Kuznetsov ([2205.14076](https://arxiv.org/abs/2205.14076), Theorem 3.6; Theorems 6 and 16 in the OPODIS 2023 version) prove it for `n`
processes and show that it is optimal. We apply the formula to a zone of `s` members. Steps 2-5 are ordinary quorum intersection.

**`K`-fold collateral is necessary.** If any `q` approvals suffice for acceptance, every accepted payment is honoured in full, nobody else bears a loss and nothing is collected from a cheater afterwards, then at least `K(s)*w` must be locked
for a slot of value `w`. Systems that identify the cheater and collect later are outside this statement. The finality threshold is also minimal: for `K > 1`, `c-1` always opens a hole. See Propositions 2 and 3 in the paper.
`tools/model.py` checks all of this exhaustively over 2591 parameter choices and finds the hole with `c-1`.

**Deleting records.** The proof needs an honest relay to vote at most once in its life for an `nf` and a `sigma`; it need not keep the record forever. A reservation carries the epoch `b` in which it was opened.
`SPEND`, `BURN` and `ROLL` prove `0 <= now - b <= L` (`L = 63`) without showing `b`. The relay's epoch `e` only moves forward; it accepts `e-G <= now <= e+1` (`G = 8`) and tags the record with `now`.
A record with tag `t` is deleted when `t + G + L < e`. *Why this is safe:* `nf` fixes `R` and hence `b`, and `b <= t` was proved when the record was added. Any later accepted request needs
`b >= now - L >= e - G - L > t >= b`, a contradiction. The argument does not use correct or synchronised clocks, only that a relay's own epoch never goes back. `tools/prune.py` checks the rule in every state for 24 pairs `(L, G)`;
deleting one epoch early, or dropping the proof of `now >= b`, opens a hole for every pair.

## Theorem 2 (anonymity, with a common list)
**Game.** The adversary runs all relays and all other users and decides what is approved. It makes honest users `SPEND`, `BURN`, `ROLL`, `CLAIM` and `PASS`, and chooses events, zones and lists. Once, it names two honest reservations `rho_0`, `rho_1`;
the challenged event is spent from `rho_b`. The game goes on and the adversary guesses `b`. Conditions that exclude trivial wins:
- (K1) `rho_0` and `rho_1` have the same `Z`; both are certified, not burned and in the list used for the challenge.
- (K2) Later orders are feasible in both worlds: enough free slots and balance.
- (K3) The closing list and the certificate pool are common and contain the closing leaves of both. Nobody returns to an old backup.
- (K4, challenge on `PASS`) Instead of reservations the adversary names two listed, unspent notes `mu_0`, `mu_1` of two honest users, bound to the same `Z`, not inside an unfinished step, both large enough. If the recipient is the adversary, the amount opened to it is the same in both worlds.

**Claim.** For `h` honest users and `m` honest messages, `|P(b'=b) - 1/2| <= h * Adv_PRF(H) + m^2/|F|`. No random oracle is needed; the assumptions are that `H(.,sk,...)` is a pseudorandom function and that the setup was honest.
Network addresses and timing are excluded.

*Proof.*
1. **Simulate the proofs.** Groth16 is perfectly zero knowledge, so the distribution does not change and no witness is used any more.
2. **Replace `H(.,sk_u,...)` by a random function `f_u`,** one PRF step per user. `sk_u` appears nowhere else.
3. **Drop collisions:** `rid` and `r` are fresh; a repeat has probability at most `m^2/|F|`.
4. **What is left does not depend on `b`.** Accounts, `C`, `R`, `nf` and padding are values of `f_u` at different inputs: independent and uniform.
   - `SPEND`: `nf` appears for the first time; `tag` and the signature come from a fresh key; the event, `Z` and the top root are the same in both worlds; the root commitment `H(20, root, s)` and `V = H(14, w, s)` look random (assuming `H` keyed by `s` is a PRF).
   - `BURN`: a spent slot sends padding, a free slot an `nf` never seen; both are fresh. Certificates of the approved values are spread without telling real from padding.
   - `ROLL`: `sigma` appears for the first time; refund and balance are only inside `C`; `mode` depends on relay answers and `K`, not on `b`.
   - `CLAIM`: the marks are values of `f_u` at new inputs, and so is the padding. Not even the payer sees in which step a payment was collected.
   - `PASS`: `omega = f_u(13, leaf)`. The payer knows the leaf, but `f_u` is secret and the input is used once: a note goes into a `CLAIM` or a `PASS`, never both.
   - Certificates sent after a refused step are those of the whole list (K3). ∎

**Bugs found by writing this proof.** Up to v0.9 a client resent *its own* closing certificates after a refused step, which linked spends to the account even without an attack. In v0.40-0.42 a note inside an unfinished `CLAIM` could still be passed: this would have linked
it to the account and could have locked the account. `refresh` also skipped prepared `PASS` proofs, which showed their age. All are fixed and have regression tests. `transcripts_do_not_depend_on_who_spent` plays the game in both worlds and compares the
equality pattern of everything relays see; it catches equalities and does not replace the proof.

**Not hidden.** `Z`, the type and the time of a message; that a `PASS` spends received money; several uses of one slot are linked to each other (not to the account). If `sk` leaks, the past is opened. A rare `Z` or a rare root is a fingerprint.

## Theorem 2' (anonymity, list-free path)
`zkp cash` uses this path. The game is that of Theorem 2, except that the adversary also knows every relay's joint-signing key and answers `NONCE` and `SEAL` as it likes. Instead of (K1), `rho_0` and `rho_1` have the same `Z`, are neither burned nor expired, and
**the client holds a valid signature for each**. (K2) covers signatures too: if the adversary refuses a signature and an order becomes infeasible in only one world, the game is void. **Claim:** the bound is the same, and Theorem 4 with its leak is not needed.

*Proof.* Steps 1-3 as above. In addition:
- *A witness always exists.* The client stores a signature only if the equation checked by the circuit holds, so no signature given by the adversary makes proving fail in one world only. Zero knowledge hides the signature, its `f+1` signers and the leaf.
- *The ring is common.* It comes from the network file and is the same public input for everyone; a different file is a different network.
- *Signature requests do not depend on `b`.* A request names a leaf that was just sent or certified, randomly chosen signers and nonce sums. One rule decides which leaves are requested: *every new leaf, real or padding, is requested once at birth, and again at each
  start until it is signed.* ∎

**Bugs found by writing this proof (fixed).** A payment of exactly the slot value sent and signed no change leaf, so relays learned that the amount equalled the slot. Padding whose signature had been refused was not requested again like real leaves, which would have shown the number of spent slots.

## Theorem 3 (the privacy price of choosing a zone)
Let all users choose from the same menu of `M` zones **with equal `K`**. Even if the adversary knows everyone's location and selection rule, seeing `Z` multiplies its probability of naming the owner of a spend by at most `M`.

*Proof.* The success probability is `sum_Z max_u P(u)P(Z|u) <= max_u P(u) * sum_Z max_u P(Z|u) <= max_u P(u) * M`. ∎ (The known min-capacity bound.) If `k` reservations of one user can be linked, the bound is `M^k`.

## Theorem 4 (a common list without consensus)
Relays see certificates in different orders, so there is no single list, and a malicious relay could give everyone a different one and recognise users by their root. Each relay therefore publishes its own list; the client takes lists approved by `n-f` relays (`HEAD`) and picks, in random order, the first
**eligible** one: it is at the *common position*, contains the client's leaf, and contains three quarters of the last `cap/2` leaves of at least `f+1` other lists.

1. **No personal lists.** Two different roots for the same `(j, generation, length)` cannot both be approved, because two strong approvals share an honest relay. The client asks everyone for their position, takes the `(n-f)`-th most advanced one, `H`, and uses only lists exactly at `H`.
   `H` lies between the least and the most advanced honest publisher.
2. **No narrow lists.** One of the `f+1` other lists is honest, so the chosen list contains three quarters of its recent leaves.
3. **Censorship tells little on average.** Among users whose leaf is in every honest list, seeing the chosen *list* multiplies average guessing success by at most `1 + f/(n-f+1) < 1.5` if all honest publishers are at the same length,
   and by at most `h * ((n-f)/(n-2f) + f/(n-2f+1))` if they are at `h` lengths.

*Proof of (3).* Eligibility depends on public lists, not on the user. If all are at one length, all `n-f` honest publishers are eligible: `P(j|u) <= 1/(n-f)` for honest `j`, and `<= 1/(n-f+1)` for a malicious `j` that contains the user. Sum over `j`. In general at least `n-2f` honest publishers have reached
`H`; sum over the `h` positions, then use the step of Theorem 3. ∎ (For users who look at the same time and can get the same answers.) Attacks through old generation numbers and through lengths worked against earlier versions and are regression tests.

## Theorem 5 (programs)
For the same `(program, until, nul)`, two different results cannot both be certified. *Proof.* Two sets of `n-f` share at least `n-2f > f` relays, hence an honest one, which signs only the first result. Marks are deleted under the same condition under which a new approval is refused, and epochs never go back. ∎

## Theorem 6 (notes)
Two different results cannot both be certified for one note, in whatever program or job. *Proof.* The circuit derives the note's key and last week from the note in a unique way. An honest relay signs only the first result for a pair (last week, key); two sets of `n-f` share an honest relay.
The mark stays until the note's last week, and no job can close after it. ∎ This requires an honest setup of the programs.

## Theorem 7 (sealed counts)
For one job, two different sets of votes cannot both get `n-f` lock signatures, and the locked set contains every certified vote. *Rules.* A relay signs a preparation (`PREP`) for at most one set per day. After seeing `n-f` preparations of that day it locks (`LOCK`). A locked relay signs for another set only with a preparation
certificate not older than its lock. Every promise is on disk before the signature leaves.

*Proof.* Two sets of `n-f` share at least `n-3f >= 1` honest relays, so in one day only one set can have a preparation certificate. Let `S` get `n-f` locks on day `r`; at least `n-2f` of them are honest. Suppose the first preparation certificate for another set `S'` after `r` exists. One of its signers is an honest relay locked on `S` on day `r` or later,
which must have seen an earlier certificate for `S'` that is not older than `r`: a contradiction. Inclusion: the `n-2f` or more honest relays in the first preparation certificate compared their ballot box with the set, and a certified vote is at `n-2f` or more honest relays; the two groups intersect. ∎ Clocks matter only for progress.
`tools/count.py` checks locking in all 539,517 states for `n = 4`, `f = 1`, 3 rounds, 2 sets and only malicious leaders; each of four negative controls does lock two sets.
