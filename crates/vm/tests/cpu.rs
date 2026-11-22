//! The CPU AIR. fib(10) and gcd(1071, 462) each give a 2¹⁴-row trace whose proof verifies, and
//! so does a hand-assembled program that runs all 21 operations. On fib(10), a flipped bit of c
//! fails the adder and a changed rd fails the fetch: the pre-check refuses each, and its
//! unchecked proof fails at ζ.

mod common;

use field::Fp;
use poly::{Matrix, Selectors};
use stark::air::Air;
use stark::prover::{ProveError, prove, prove_unchecked};
use stark::transcript::Transcript;
use stark::verifier::{VerifyError, verify};
use std::time::Instant;
use vm::cpu::{self, CpuAir};
use vm::decode::Op;
use vm::elf::{self, ProgramImage};
use vm::emu;

/// A transcript seeded with the statement, the exit code.
fn transcript(exit_code: u32) -> Transcript {
    let mut t = Transcript::new();
    t.absorb(b"exit code", &exit_code.to_le_bytes());
    t
}

/// The AIR and trace of a guest's run on `input`. The guests exit 0.
fn setup(bytes: &[u8], input: &[u32]) -> (CpuAir, Matrix) {
    let image = elf::load(bytes).unwrap();
    let execution = emu::run(&image, input).unwrap();
    let air = CpuAir::new(&image, 0);
    let trace = air.trace(&execution);
    (air, trace)
}

/// A copy of `m` with the cell at row r, column c set to x.
fn with_cell(m: &Matrix, r: usize, c: usize, x: Fp) -> Matrix {
    let mut values: Vec<Fp> = (0..m.height()).flat_map(|i| m.row(i)).copied().collect();
    values[r * m.width() + c] = x;
    Matrix::new(m.width(), values)
}

/// fib(10)'s AIR and trace, and the row of its first register-register `add`: op is Add's op + 1,
/// and b_imm is 0.
fn fib_add() -> (CpuAir, Matrix, usize) {
    let [fib, _] = common::guests();
    let (air, trace) = setup(&fib, &[10]);
    let add = Fp::from_u32(Op::Add as u32 + 1);
    let is_add = |row: &[Fp]| row[cpu::OP] == add && row[cpu::B_IMM] == Fp::ZERO;
    let r = (0..trace.height()).find(|&r| is_add(trace.row(r))).unwrap();
    (air, trace, r)
}

/// `verify`'s verdict on `prove_unchecked`'s proof of `trace`, for a run that exits 0.
fn unchecked(air: &CpuAir, trace: &Matrix) -> Result<(), VerifyError> {
    let proof = prove_unchecked(air, trace, &mut transcript(0));
    verify(air, trace.height(), &proof, &mut transcript(0))
}

#[test]
fn guests_prove_and_verify() {
    let [fib, gcd] = common::guests();
    let runs: [(&[u8], &[u32]); 2] = [(&fib, &[10]), (&gcd, &[1071, 462])];
    for (bytes, input) in runs {
        let (air, trace) = setup(bytes, input);
        assert_eq!(trace.height(), 1 << 14);
        let proof = prove(&air, &trace, &mut transcript(0)).unwrap();
        let verdict = verify(&air, trace.height(), &proof, &mut transcript(0));
        assert_eq!(verdict, Ok(()));
    }
}

#[test]
fn a_flipped_c_bit_fails_a_constraint() {
    let (air, trace, r) = fib_add();
    let bad = with_cell(&trace, r, cpu::C, Fp::ONE - trace.row(r)[cpu::C]);
    // c₀ is still a bit, so its booleanity holds, and row r − 1 reads only clk, active and pc from
    // row r. Constraints 0–163 read c only for booleanity, so the first to fail is the first that
    // reads c's value: 164, the adder's low limb, lo(a) + lo(b) − lo(c) − 2¹⁶·k0.
    let refused = prove(&air, &bad, &mut transcript(0)).err();
    let expected = ProveError::Constraint {
        row: r,
        constraint: 164,
    };
    assert_eq!(refused, Some(expected));
    assert_eq!(unchecked(&air, &bad), Err(VerifyError::Zeta));
}

#[test]
fn a_changed_rd_fails_the_fetch() {
    let (air, trace, r) = fib_add();
    // Another nonzero register, so rd_zero stays right. No `eval` constraint reads rd, so only the
    // fetch tuple changes, and the program table no longer supplies it.
    let rd = trace.row(r)[cpu::RD].to_u32();
    let bad = with_cell(&trace, r, cpu::RD, Fp::from_u32(rd % 31 + 1));
    let refused = prove(&air, &bad, &mut transcript(0));
    assert!(matches!(refused, Err(ProveError::Bus { .. })));
    assert_eq!(unchecked(&air, &bad), Err(VerifyError::Zeta));
}

#[test]
fn every_operation_proves() {
    // fib and gcd never run SLT, XOR, SRA, SLL or SRL with a register amount, BLT or BGE, so this
    // program pins the AIR's completeness, and the emulator's agreement with it, for all 21
    // operations. Its words are checked against LLVM's assembler. Each mine, `mul a0, a0, a0`, is
    // Invalid. Every taken branch or jump skips one and every untaken branch's target is one, so
    // a wrong branch decision stops the run.
    let mine = 0x02a5_0533;
    let program: [u32; 42] = [
        0x8000_0437, // 1000 lui s0, 0x80000
        0x0050_0493, // 1004 addi s1, zero, 5
        0xffd0_0913, // 1008 addi s2, zero, -3
        0x0124_82b3, // 100c add t0, s1, s2
        0x4124_8333, // 1010 sub t1, s1, s2
        0x0099_13b3, // 1014 sll t2, s2, s1
        0x0099_2e33, // 1018 slt t3, s2, s1
        0x0099_3eb3, // 101c sltu t4, s2, s1
        0x0124_cf33, // 1020 xor t5, s1, s2
        0x0099_5fb3, // 1024 srl t6, s2, s1
        0x4099_55b3, // 1028 sra a1, s2, s1
        0x0124_e633, // 102c or a2, s1, s2
        0x0124_f6b3, // 1030 and a3, s1, s2
        0xffe9_2713, // 1034 slti a4, s2, -2
        0xfff4_b793, // 1038 sltiu a5, s1, -1
        0xfff4_c813, // 103c xori a6, s1, -1
        0x7f04_e993, // 1040 ori s3, s1, 0x7f0
        0x0f09_7a13, // 1044 andi s4, s2, 0xf0
        0x0004_1a93, // 1048 slli s5, s0, 0
        0x01f4_5b13, // 104c srli s6, s0, 31
        0x41f4_5b93, // 1050 srai s7, s0, 31
        0x0000_1c17, // 1054 auipc s8, 0x1
        0x0000_2cb7, // 1058 lui s9, 0x2
        0x012c_a423, // 105c sw s2, 8(s9)
        0x008c_ad03, // 1060 lw s10, 8(s9)
        0x0094_8463, // 1064 beq s1, s1, +8, taken
        mine,        // 1068
        0x0094_9463, // 106c bne s1, s1, +8, not taken
        0x0099_4463, // 1070 blt s2, s1, +8, taken
        mine,        // 1074
        0x0099_5463, // 1078 bge s2, s1, +8, not taken
        0x0099_7463, // 107c bgeu s2, s1, +8, taken
        mine,        // 1080
        0x0099_6463, // 1084 bltu s2, s1, +8, not taken
        0x0080_00ef, // 1088 jal ra, +8
        mine,        // 108c
        0x0000_0d97, // 1090 auipc s11, 0
        0x00cd_8267, // 1094 jalr tp, 12(s11)
        mine,        // 1098
        0x05d0_0893, // 109c addi a7, zero, 93
        0x0070_0513, // 10a0 addi a0, zero, 7
        0x0000_0073, // 10a4 ecall
    ];
    let mut words = Box::new([0; abi::WORDS]);
    words[0x1000 / 4..][..program.len()].copy_from_slice(&program);
    let image = ProgramImage {
        entry: 0x1000,
        words,
        code: 0x1000..0x10a8,
    };
    let execution = emu::run(&image, &[]).unwrap();
    assert_eq!(execution.exit_code, 7);
    let registers = [
        (1, 0x108c),       // ra
        (4, 0x1098),       // tp
        (5, 2),            // t0
        (6, 8),            // t1
        (7, 0xffff_ffa0),  // t2
        (8, 0x8000_0000),  // s0
        (9, 5),            // s1
        (10, 7),           // a0
        (11, 0xffff_ffff), // a1
        (12, 0xffff_fffd), // a2
        (13, 5),           // a3
        (14, 1),           // a4
        (15, 1),           // a5
        (16, 0xffff_fffa), // a6
        (17, 93),          // a7
        (18, 0xffff_fffd), // s2
        (19, 0x7f5),       // s3
        (20, 0xf0),        // s4
        (21, 0x8000_0000), // s5
        (22, 1),           // s6
        (23, 0xffff_ffff), // s7
        (24, 0x2054),      // s8
        (25, 0x2000),      // s9
        (26, 0xffff_fffd), // s10
        (27, 0x1090),      // s11
        (28, 1),           // t3
        (29, 0),           // t4
        (30, 0xffff_fff8), // t5
        (31, 0x07ff_ffff), // t6
    ];
    for (reg, value) in registers {
        assert_eq!(execution.fin[reg], value, "x{reg}");
    }
    let air = CpuAir::new(&image, 7);
    let trace = air.trace(&execution);
    // Each operation's selector is set on some row.
    let executed = |op| (0..trace.height()).any(|r| trace.row(r)[cpu::SEL + op] == Fp::ONE);
    assert!((0..21).all(executed));
    let proof = prove(&air, &trace, &mut transcript(7)).unwrap();
    let verdict = verify(&air, trace.height(), &proof, &mut transcript(7));
    assert_eq!(verdict, Ok(()));
}

#[test]
#[ignore = "timing: cargo test -p vm --release --test cpu -- --ignored --nocapture"]
fn timing() {
    let [fib, gcd] = common::guests();
    let runs: [(&str, &[u8], &[u32]); 2] = [
        ("fib(10)", &fib, &[10]),
        ("gcd(1071, 462)", &gcd, &[1071, 462]),
    ];
    for (name, bytes, input) in runs {
        let (air, trace) = setup(bytes, input);
        let start = Instant::now();
        let proof = prove(&air, &trace, &mut transcript(0)).unwrap();
        let proved = start.elapsed();
        let start = Instant::now();
        let verdict = verify(&air, trace.height(), &proof, &mut transcript(0));
        let verified = start.elapsed();
        assert_eq!(verdict, Ok(()));
        let (n, main, public) = (trace.height(), air.width(), air.public_columns().len());
        // A query's aux row has the aux width. `eval`'s constraints are counted on zero rows, at
        // any point off H, and the bus adds 3: the helper's, Z's transition and is_first·Z.
        let aux = proof.queries[0][1].row.len();
        let zeros = vec![Fp::ZERO; main + public];
        let (row, sel) = (&zeros[..main], Selectors::<Fp>::at(n, Fp::GENERATOR));
        let constraints = air.eval(row, row, &zeros[main..], &sel).len() + 3;
        let size = proof.to_bytes().len();
        println!(
            "{name}: n = {n}, {main} main, {public} public and {aux} aux columns, {constraints} \
             constraints, prove {proved:?}, verify {verified:?}, {size} bytes"
        );
    }
}
