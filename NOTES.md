# Notes

## S06: guest instruction sets

The distinct mnemonics in each guest's release ELF, from the toolchain's `llvm-objdump`, run at the
repo root after `cargo build --release` in `guests/`:

```sh
OBJDUMP="$(rustc --print sysroot)/lib/rustlib/aarch64-apple-darwin/bin/llvm-objdump"
"$OBJDUMP" -d -M no-aliases --no-show-raw-insn guests/target/riscv32i-unknown-none-elf/release/fib \
  | awk '/^ *[0-9a-f]+:/ {print $2}' | sort -u
```

`-M no-aliases` prints the instructions themselves rather than pseudo-instructions such as `li`,
`mv`, `j`, `ret`, `beqz` and `snez`.

- fib, 45 instructions: add, addi, andi, auipc, beq, bltu, bne, ecall, jal, jalr, lui, lw, slli,
  sltu, srli, sw.
- gcd, 73 instructions: add, addi, and, andi, auipc, beq, bgeu, bltu, bne, ecall, jal, jalr, lui,
  lw, or, slli, sltu, srli, sub, sw. Its loop picks which operand to subtract without a branch,
  with sltu, sub and and.

Both are base integer ops, LW, SW and ECALL only. There are no byte or halfword accesses, no calls
to `memcpy` (the symbol table holds only `_start` and `__guest_main`) and no compressed
instructions (`e_flags` is 0).

One thing had to be fixed. With `options(noreturn)` on `exit`'s ecall, LLVM followed it with a trap
for `unreachable`: `unimp`, which is `csrrw zero, cycle, zero` (0xc0001073), a Zicsr instruction.
rustc doesn't mark the asm call `noreturn`, so LLVM's exemption for traps after noreturn calls
doesn't apply, and stable Rust can't turn the trap off. `exit` now loops back to its ecall instead.

## S07: cycle counts

`execution.cycles.len()` for each run, all exiting with status 0:

| Guest | Input     | Journal    | Cycles |
| ----- | --------- | ---------- | -----: |
| fib   | 10        | 55         |     94 |
| fib   | 1000      | 1556111435 |   6034 |
| gcd   | 1071, 462 | 21         |    167 |

fib's loop is six instructions per step (add, four addi and bne, at 0x1048–0x105c in the
disassembly), so fib(n) takes 6n + 34 cycles for n ≥ 1. gcd's subtraction loop is nine (sltu,
addi, three sub, two and, beq and bne), and (1071, 462) takes 12 subtractions, 108 of its 167
cycles.

## S08: the CPU AIR

The columns, in `vm::cpu`'s layout:

- 174 main: clk, active and pc (3); the fetched op, rs1, rs2, rd, imm_lo, imm_hi, b_imm and
  rd_zero (8); one selector per `Op` (21); the bits of a, b and c, and the one-hot shift amount
  sh (128); v2, m and rd_val as limb pairs (6); and k0, k1, lt, eq, eq_inv, taken, guard_inv
  and mult (8).
- 8 public: the program table, each code word's fetched values on row pc / 4.
- 8 aux base columns: the bus's one paired helper, for the fetch and the table, and Z, each an Fp4
  column.

There are 244 `eval` constraints and 3 for the bus (the helper's, Z's transition and is_first·Z),
of degree at most 3, and 2 interactions per row.

From `cargo test -p vm --release --test cpu -- --ignored --nocapture`:

| Guest | Input     |   n | Prove  | Verify | Proof size    |
| ----- | --------- | --: | -----: | -----: | ------------: |
| fib   | 10        | 2¹⁴ | 2.76 s | 7.1 ms | 431,236 bytes |
| gcd   | 1071, 462 | 2¹⁴ | 2.76 s | 7.1 ms | 431,236 bytes |

Both traces have the minimum 2¹⁴ rows, so the two proofs have the same size and cost.

## S09: the memory argument

The columns, in `vm::cpu`'s layout:

- 194 main: S08's 174, plus 4 prev_ts, 8 r bits, ram_new, rd_old and fin (2 each), fts and
  range_mult.
- 13 public: the program table's 8, init lo and hi, jsel, and out lo and hi.
- 40 aux base columns: 9 helpers, which pair the fractions in order and leave the last alone, and
  Z, each an Fp4 column.

There are 256 `eval` constraints and 11 for the bus (the 9 helpers', Z's transition and
is_first·Z), 267 in all, of degree at most 3. Each row puts 17 fractions on the bus: the fetch and
the table; for each of the 4 accesses, its consumption, production and ordering lookup; the range
table; and the initial and final tuples.

From `cargo test -p vm --release --test cpu -- --ignored --nocapture`:

| Guest | Input     |   n | Prove  | Verify | Proof size    |
| ----- | --------- | --: | -----: | -----: | ------------: |
| fib   | 10        | 2¹⁴ | 3.85 s | 7.5 ms | 446,212 bytes |
| gcd   | 1071, 462 | 2¹⁴ | 3.83 s | 7.5 ms | 446,212 bytes |
