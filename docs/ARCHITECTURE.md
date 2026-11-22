# Architecture

## 1. The pipeline

A guest is `no_std` Rust built for `riscv32i-unknown-none-elf`. `elf::load` gives a
`ProgramImage`, `decode` the `ProgramTable` of 21 AIR operations, `emu::run` an `Execution` with
its memory log, `CpuAir::trace` the trace, and the STARK a `Proof`.

`vm::prove(elf, input)` runs this and returns the public values (input, output, exit code) with
the proof. `vm::verify(elf, public, proof)` checks it against the ELF and the public values
alone, from which it rebuilds every public column. The `zkvm` CLI has `run`, `prove` and `verify`.

## 2. The trace layout

One row per cycle, then padding, for n = max(2¹⁴, the next power of two above the cycle count).
Row i is also memory word i's boundary row, hence n ≥ 2¹⁴.

| Main | Columns |
|---|---|
| 0–10 | clk, active, pc; fetched op, rs1, rs2, rd, imm_lo, imm_hi, b_imm, rd_zero |
| 11–31 | one selector per operation |
| 32–159 | bits of a, b, c; the one-hot shift amount |
| 160–173 | limb pairs v2, m, rd_val; k0, k1, lt, eq, eq_inv, taken, guard_inv, mult |
| 174–193 | prev_ts and 2 gap bits per access; limb pairs ram_new, rd_old, fin; fts, range_mult |

Public, 13: the program table's 8, init lo and hi (the initial memory), jsel (the journal window)
and out lo and hi (the claimed journal). Aux, 40: 9 helpers and Z, each an Fp4 column.

## 3. The bus

One LogUp sum of fractions m/(γ − Σ_j β^j·t_j), with γ, β ∈ Fp4 drawn after the main commitment
and t₀ the tag FETCH, MEM or RANGE. Each row adds 17:

- the fetch (active, [FETCH, pc, fetched]) and the program table (−mult, [FETCH, 4·clk, its 8
  public values]);
- for each of the 4 accesses at ts = 4c + s (rs1, rs2, RAM, rd), with flag μ, its consume
  (−μ, [MEM, w, prev_ts, old]), produce (μ, [MEM, w, ts, new]) and ordering lookup
  (μ, [RANGE, q]), where ts − prev_ts − 1 = 4q + r;
- the range table, which is clk: (−range_mult, [RANGE, clk]);
- init (1, [MEM, clk, 0, init]) and final (−1, [MEM, clk, fts, fin]).

So q < n and r < 4 put the gap in [0, 4n), which, as 8n < p, excludes a negative gap, at least
p − 4n − 1 in the field: prev_ts < ts. Row i is word i's boundary and clk counts the rows, so
each word has one initial and one final tuple. By the multiset equality each produced tuple is
consumed once, and by induction in ts order each read returns the latest write. The address pins
(237–239) keep LW and SW in RAM, the program table keeps registers below 32, and x0 starts at 0,
as segments load only into RAM, and the rd_zero mask zeroes its writes.

## 4. The statement

The statement is (program identity, input, output, exit code), plus log₂ n in [14, 22]. The
identity is SHA-256 of the entry, the code range and all 2¹⁴ words. `vm::transcript` absorbs, each
under its own label and length-framed: the name "mini-zkvm", the identity, log₂ n, the input, the
output and the exit code. It precedes every commitment because the public columns, never
committed, enter the verifier only linearly at ζ: absorbed later, a statement could be chosen
after ζ to agree with an honest proof.

## 5. What is assumed, and the security level

SHA-256 is a random oracle, for the Merkle trees and Fiat–Shamir, and FRI, at blowup 4
(ρ = 1/4) with 64 queries, folding by 2 and no grinding, is sound under the ethSTARK conjecture.
Challenges are in Fp4, |Fp4| = p⁴ ≈ 2^123.6. At n = 2¹⁴ and 2²²:

- FRI: a query gives 2 bits under the conjecture, 128 in all, and less than 1 under the proven
  Johnson bound. The folds err with probability under 8n/p⁴, |layer|/p⁴ each by the proximity
  gap: 2⁻¹⁰⁶ and 2⁻⁹⁸.
- LogUp, the largest: if the bus is unbalanced, Σ m/(γ − Σ_j β^j·t_j) is a nonzero rational
  function in (γ, β). With N = 17n fractions and tuples of at most 10 entries, its cleared
  numerator has total degree under 9N; adding N/p⁴ for a pole, bivariate Schwartz–Zippel gives
  10N/p⁴: 2⁻¹⁰² and 2⁻⁹⁴.
- The check at ζ: if Σ_k α^k·C_k ≠ Z_H·Q, the difference has degree under 3n, so 3n/p⁴: 2⁻¹⁰⁸
  and 2⁻¹⁰⁰.
- The α-combination: degree 266 in α, for 267 constraints, so 2⁻¹¹⁵, negligible.

So the conjectured level is near 100 bits, set by LogUp: 102 at the tests' n = 2¹⁴, about 94 at
n = 2²². Under the Johnson bound, FRI caps it below 64.

## 6. What isn't provided

Zero knowledge (nothing is blinded, and openings reveal trace values), recursion, precompiles,
the M extension (MUL, DIV, REM), and byte and halfword memory.

## 7. Constraint inventory

Columns, is_first and is_last count 1; constants and is_transition, of degree 1 in X, count 0.

| Group | Constraints | Count | Max degree |
|---|---|--:|--:|
| Row structure | 0–6 | 7 | 2 |
| Selectors | 7–29 | 23 | 2 |
| Booleanity | 30–159 | 130 | 2 |
| Operands | 160–163 | 4 | 2 |
| Adder and flags | 164–169 | 6 | 3 |
| Bitwise and shifts | 170–233 | 64 | 3 |
| rd's value | 234–235 | 2 | 3 |
| Control flow | 236–239 | 4 | 3 |
| ECALL | 240–243 | 4 | 2 |
| Memory | 244–255 | 12 | 2 |
| Bus helpers | 256–264 | 9 | 3 |
| Z's transition, is_first·Z | 265–266 | 2 | 2 |

## 8. Bench

Single-threaded on an Apple M5 Pro (aarch64-apple-darwin), from
`cargo test -p vm --release --test zkvm -- --ignored --nocapture`:

| Run | Cycles | n | Prove | Verify | Proof |
|---|--:|--:|--:|--:|--:|
| fib(10) | 94 | 2¹⁴ | 3.88 s | 8.0 ms | 446,212 B |
| gcd(1071, 462) | 167 | 2¹⁴ | 3.86 s | 7.6 ms | 446,212 B |
| fib(4000) | 24,034 | 2¹⁵ | 7.93 s | 8.2 ms | 487,460 B |
| fib(8000) | 48,034 | 2¹⁶ | 16.18 s | 8.9 ms | 530,756 B |
