# Security

This is a research prototype. It has not been audited, and the payment circuits use a setup with a fixed seed: anyone who reads the code can make
false payment proofs. Do not use it with real value or real personal data.

## Reporting a problem
Nothing here protects real value, so please open an issue. Useful to include:
- the version (commit) and the operating system,
- what an attacker controls: a page, a relay, a request file, the network,
- the steps or a failing test.

## What to look at first
Problems in the circuits, the `.zk` compiler, the signature code, the two handshakes and the decoding of data from strangers matter most.
Known limits are listed in [docs/PROTOCOL.md](docs/PROTOCOL.md), and open work in [docs/RELATED.md](docs/RELATED.md#open-work).

## Found and fixed
| Fixed in | Problem | Effect |
|---|---|---|
| December 2026 | a request could claim an epoch near the end of the number range; the sum overflowed under the relay's lock | one `SPEND` without an account or a valid proof stopped a payment relay until it was restarted. Only builds without `--release` (which the examples use) check sums; release builds were not affected |
| December 2026 | the same kind of overflow in the epoch of a priority token and the closing week of a job folder | the thread serving that request, or the command that opened the folder, stopped |
| December 2026 | a compact proving key could claim any length for its verifying key | a malicious site or request file could make the client ask for terabytes of memory and die |

`tests/hostile.rs` looks for problems of this kind: it sends every relay command with every field in every bad form, and feeds damaged files to the readers.
It is not a proof that none are left.
