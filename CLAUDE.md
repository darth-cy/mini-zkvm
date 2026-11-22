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
  which forbids it. The one exception is `guest-sdk/`, which is outside the
  root workspace and a member of `guests/`'s workspace that doesn't inherit its
  lints. A bare-metal guest needs `unsafe` for memory-mapped I/O, `exit`'s ecall
  and the entry symbol, and the spec's one macro, `entry!`, lives there too.
  The guests themselves forbid `unsafe`.
- Concrete types (`Fp`, `Fp4`, …). No trait-generic field, polynomial,
  commitment or transcript abstractions, and nothing added because a later
  stage might need it. The one exception is `stark::air::Field`, a method-less
  trait over `Fp` and `Fp4`. It lets one AIR definition be evaluated on the
  prover's coset and at the verifier's ζ.
- Correctness and readability outrank performance and breadth.
- Before committing, all of these pass with no warnings:
  `cargo fmt --all --check`, `cargo clippy --workspace --all-targets -- -D warnings`,
  `cargo test --workspace`, and in `guests/`, `cargo fmt --all --check` and
  `cargo clippy -- -D warnings` (`guest-sdk/` is a member there). CI
  (`.github/workflows/ci.yml`) runs the same checks and rejects any `source =`
  entry in either `Cargo.lock`; keep it in sync.
- Commit as the configured git user, with no `-c user.*` overrides. No
  `Co-Authored-By` trailers on commits, no generated-by footers on PRs.

## Layout

- `crates/field`: BabyBear `Fp` (Montgomery form) and `Fp4 = Fp[X]/(X^4 − 11)`.
- `crates/poly`: NTT, coset LDE, Horner, Lagrange and `eval_sparse`, the AIR
  selectors, and the row-major trace `Matrix`.
- `crates/stark`: `hash` (SHA-256), `merkle` (commitments to matrix rows),
  `transcript` (Fiat–Shamir), `fri` (the low-degree test), and `air`, `prover`,
  `verifier` (a univariate STARK for one AIR, with a LogUp bus).
- `crates/abi` (`no_std`): the memory map, the windows' `capacity` and the ecall
  numbers, shared by the SDK and the host.
- `crates/vm`: `elf` (the loader into a `ProgramImage`), `decode` (the
  `ProgramTable` of AIR operations), `emu` (the emulator and its memory log),
  `cpu` (the CPU AIR, with the memory argument, and its trace builder),
  `prove`/`verify` (the statement's prover and verifier), and the `zkvm` CLI in
  `src/bin/zkvm.rs`.
- `guest-sdk/`: `entry!`, crt0, input and journal access, `exit`, the panic
  handler and the linker script.
- `guests/`: its own workspace, the two guests `fib` and `gcd` plus
  `guest-sdk/` as a member.
- `docs/ARCHITECTURE.md`: the design end to end, with the security estimate,
  the constraint inventory and the bench.
