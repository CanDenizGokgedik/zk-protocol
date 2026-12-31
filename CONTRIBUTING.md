# Contributing

The most useful contribution is review: of the theorems, the circuits and the protocol. See the [open work](docs/RELATED.md#open-work).

Before you open a pull request:

    cargo clippy --all-targets -- -D warnings
    cargo test -- --test-threads=4
    python3 tools/model.py

- A change to a rule of the protocol needs a test that fails without it.
- Length fields in data from strangers are checked before anything is allocated or decoded.
- Numbers in data from strangers are bounded, or added with `saturating_add` or `checked_add`; a new command or reader goes into `tests/hostile.rs`.
- Claims about novelty or speed need a source or a measurement, with its conditions.

Contributions are accepted under the [Apache License 2.0](LICENSE).
