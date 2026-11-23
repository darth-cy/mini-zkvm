# mini-zkvm

A toy zkVM for teaching. `no_std` Rust guests compile to RV32I. The VM runs them, then proves the
run with a STARK (AIR + FRI) over BabyBear. Every primitive is written here, with zero third-party
crates. There is no recursion, no precompiles and no zero-knowledge.

## Quick start

`rustup` installs the toolchain pinned in `rust-toolchain.toml` on first use.

```sh
(cd guests && cargo build --release)
cargo build --release --bin zkvm

G=guests/target/riscv32i-unknown-none-elf/release
target/release/zkvm run    $G/fib 10                  # output: 55
target/release/zkvm prove  $G/gcd 1071 462 -o gcd.proof
target/release/zkvm verify $G/gcd gcd.proof           # OK
```

Inputs are decimal `u32` words. The two guests are `fib` (n → F(n) mod 2³²) and `gcd` (a, b →
gcd(a, b)).

## Layout

- `crates/field`, `crates/poly`: BabyBear, its degree-4 extension, NTT and polynomials.
- `crates/stark`: SHA-256, Merkle, Fiat–Shamir, FRI, and the STARK prover and verifier.
- `crates/vm`: ELF loader, emulator, CPU AIR with its memory argument, and the `zkvm` CLI.
- `guest-sdk/`, `guests/`: the guest runtime and the two guests.

`docs/ARCHITECTURE.md` covers the design, the security estimate and the benchmarks. Run the tests
with `cargo test --workspace`.
