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
