# hekate-fuzz

The fuzz target `verify` hands the verifier arbitrary proof bytes for one fixed statement
and fails on any panic. The statement, in `src/lib.rs`, reaches the chiplet loop,
both bus kinds, the fixed tree and the outer argument, and the input's first byte
picks one of its three configurations, base mode, the fixed tree and zero knowledge.

The corpus starts from honest proofs. `seed` proves the statement
in each configuration through `hekate-prover-sys`, which links the signed
prover cdylib its manifest pins, and writes a proof to `corpus/verify`
only after the verifier accepts it. From the repository root:

```
cargo run --manifest-path fuzz/Cargo.toml --release --features seed --bin seed
cargo +nightly fuzz run verify
```

CI runs both whenever this package or a crate
it reaches changes, and fuzzes for five minutes.
