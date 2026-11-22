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
