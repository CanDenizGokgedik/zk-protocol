# Related work, claims and open work
| Work | What comes from it | Difference |
|---|---|---|
| **How to Tame Multiple Spending** (Bezerra, Kuznetsov, [2205.14076](https://arxiv.org/abs/2205.14076); peer reviewed as *A Tight Bound on Multiple Spending*, OPODIS 2023) | **the formula for `K` and its optimality**; each process choosing its own quorum | no collateral: what happens after a double spend is left open. The spender is known, there is no privacy and no refund, and the approving process picks the quorum, not the spender |
| UACS (CCS 2019) | hidden updatable state | central database; the cheater is identified and billed later. Here nobody is identified and there is no loss |
| Breaking the f+1 Barrier (2301.10149), Fractional Payments (2405.05645) | partial quorum, later closed by a full one | anonymity does not seem to be a goal; probabilistic, `n > 8f`, but may need fewer than `f+1` approvals |
| Zef (2201.05671) | anonymous payment without consensus | full quorum; the user picks no subset; validators see the spending account. A real payment system, which ours is not |
| **PaxPay** (AFT 2025; conference version read) | payment without consensus that also hides the spending account. **The closest rival on privacy, and better in several ways:** no common list, no wait, no collateral, no leaked zone | verifies the approval signature inside the proof; needs `2f+1` signatures. Acceptance with less than a full quorum, and what follows from it, is not discussed. That is our only difference |
| StealthDust (2412.16648; read up to the proofs) | a partial quorum whose members stay secret | hides validators, not customers; `n > 8f`; we saw no collateral |
| LDSP (ICDCS 2021; only the slides were read) | the customer picks from overlapping member groups and hides in the group's crowd | on-chain arbiter and fund, a leader per group. The choice does not change the collateral |
| Snappy (2001.01278); Reusable Private Payment Guarantees (Madhusudan et al.) | **collateral plus a small approving group**; the second adds privacy | on-chain collateral and majority approval; in the second the cheater is identified and compensation depends on it |
| Consensus Number of Untraceable Cryptocurrencies (2607.20929) | synchronisation power of anonymous payments | a shared-memory object that prevents double spending entirely; no Byzantine quorum, bounded copies or collateral |
| PayOff (2408.06956) | commitment to the account state | central bank; the double spender is identified |
| zk-promises (USENIX Security 2025) | hidden programmable state | global bulletin board or trusted server |
| Location-aware path selection in Tor (DeNASA, CLAPS; search summaries only) | what a location-based choice leaks | no quorum or collateral. The idea of Theorem 3 is known there |

That collateral covers a double spend is known since Snappy and **is not novel by itself**. Letting the user pick the approving group is in LDSP, and the exact bound on copies is in 2205.14076. Up to v0.31 this project treated "zone size determines the collateral exactly" as its distinguishing point. **That claim was withdrawn.**

**Candidate claim (narrowed).** Turning the known bound `K` into a system in which the spender, and the collateral tied to the chosen zone, stay hidden: double spends are not caught and punished but paid from collateral locked in advance, whose size is proved but not shown; there is no consensus or common registry and nobody is identified;
after finality the surplus returns, also privately. We did not find this combination. That is an observation within the limits of our search, not a claim to be first. None of the parts is new. Our own estimate of the originality is **5/10**, down from 6/10.
Reading PaxPay did not change the novelty of the combination but narrowed its practical advantage: for anonymous payments PaxPay is more suitable in most cases; this design makes sense when fast acceptance from a nearby zone matters.

**Not read.** The full text of LDSP; ePrint 2022/1520, 2024/025, 2025/2031 and 2024/879; Bezerra's 2024 thesis. The proof parts of Madhusudan et al., the last part of 2607.20929, the appendices of Zef, the long version of PaxPay and the middle parts of the f+1 papers were read only in summary. A person should read them before anything is published.

## Open work
1. **Most valuable: an independent review** of Theorems 1-7, the circuits, the signature code, the two handshakes, the browser bridge, the language compiler and the joint setup.
2. Measurement on a real network. All latencies here are emulated or estimated.
3. A safe setup for the payment circuits, or a proof system without one. Anonymous transport.
4. Vote selling and coercion in sealed votes. The first-hit leak of `unbanned`, and ban lists longer than 64.
5. Protection of users without an account on a busy relay; protection of job networks without `--openers`; the right size of fees.
6. Relay state that still grows without bound; opening a log without reading all of it into memory.
7. Running Zef, PaxPay or Snappy on the same machine. The present comparisons are calculated from their papers.
8. Amounts above half of the collateral still need several spends that can be linked.
