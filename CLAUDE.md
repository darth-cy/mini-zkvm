# mini-zkvm

A toy zkVM for a teaching series: `no_std` Rust guests compiled to
`riscv32i-unknown-none-elf`, executed, and proven with a STARK (AIR + FRI) over
BabyBear. No recursion, no precompiles, no zero-knowledge. The only guests are
`fib` and `gcd`. Every primitive is ours.

## Standing rules

- **Zero third-party crates anywhere, tests included.** Every `[dependencies]`,
  `[dev-dependencies]` and `[build-dependencies]` entry is a path to a crate in
  this repository, in this workspace and in `guests/`. Tests write their own
  PRNG; no `rand`, `proptest`, `criterion` or similar. `Cargo.lock` must list
  only our own crates.
- Stable Rust pinned in `rust-toolchain.toml`. No nightly or unstable features,
  no cargo features, no `macro_rules!` or proc macros, no async, threads or
  interior mutability. No `unsafe`: every crate sets `[lints] workspace = true`,
  which forbids it.
- Concrete types (`Fp`, `Fp4`, …). No trait-generic field, polynomial,
  commitment or transcript abstractions, and nothing added because a later
  stage might need it. The one exception is `stark::air::Field`, a method-less
  trait over `Fp` and `Fp4`. It lets one AIR definition be evaluated on the
  prover's coset and at the verifier's ζ.
- Correctness and readability outrank performance and breadth.
- Before committing, all of these pass with no warnings:
  `cargo fmt --all --check`, `cargo clippy --workspace --all-targets -- -D warnings`,
  `cargo test --workspace`. CI (`.github/workflows/ci.yml`) runs the same checks
  and rejects any `source =` entry in `Cargo.lock`; keep it in sync.
- Commit as the configured git user, with no `-c user.*` overrides. No
  `Co-Authored-By` trailers on commits, no generated-by footers on PRs.

## Layout

- `crates/field`: BabyBear `Fp` (Montgomery form) and `Fp4 = Fp[X]/(X^4 − 11)`.
- `crates/poly`: NTT, coset LDE, Horner, Lagrange and `eval_sparse`, the AIR
  selectors, and the row-major trace `Matrix`.
- `crates/stark`: `hash` (SHA-256), `merkle` (commitments to matrix rows),
  `transcript` (Fiat–Shamir), `fri` (the low-degree test), and `air`, `prover`,
  `verifier` (a univariate STARK for one AIR, with a LogUp bus).
- Later stages add `crates/abi`, `crates/vm`, `guest-sdk/`, and the separate
  `guests/` workspace.
