//! The CPU AIR. fib(10) and gcd(1071, 462) each give a 2¹⁴-row trace whose proof of journal [55]
//! or [21] verifies, and so does a hand-assembled program that runs all 21 operations. On fib(10),
//! a flipped bit of c fails the adder, a changed rd the fetch, a wrong rs1 value the memory bus
//! and two swapped prev_ts of x0 the ordering: the pre-check refuses each, and its unchecked proof
//! fails at ζ. Claiming the journal [56] fails the journal constraint, and the honest proof fails
//! at ζ against that claim; with fin forged to match, the bus refuses the trace instead, and its
//! unchecked proof fails at ζ. An ignored test times the guests' proofs.
//!
//! The transcripts absorb only the exit code, so each test isolates the AIR's own checks. Binding
//! the whole statement into the transcript belongs to `vm::prove` and `vm::verify`, a later stage.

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
use vm::emu::{self, Execution};

/// A transcript seeded with the exit code, the only part of the statement it absorbs.
fn transcript(exit_code: u32) -> Transcript {
    let mut t = Transcript::new();
    t.absorb(b"exit code", &exit_code.to_le_bytes());
    t
}

/// A guest's image, its run on `input`, the AIR claiming the run's journal, and its trace. The
/// guests exit 0.
fn setup(bytes: &[u8], input: &[u32]) -> (ProgramImage, Execution, CpuAir, Matrix) {
    let image = elf::load(bytes).unwrap();
    let execution = emu::run(&image, input).unwrap();
    let air = CpuAir::new(&image, input, execution.journal(), 0);
    let trace = air.trace(&execution);
    (image, execution, air, trace)
}

/// `setup` for fib(10), whose journal is [55].
fn fib10() -> (ProgramImage, Execution, CpuAir, Matrix) {
    let [fib, _] = common::guests();
    setup(&fib, &[10])
}

/// The row of fib's first register-register `add`: op is Add's op + 1, and b_imm is 0.
fn first_add(trace: &Matrix) -> usize {
    let add = Fp::from_u32(Op::Add as u32 + 1);
    let is_add = |row: &[Fp]| row[cpu::OP] == add && row[cpu::B_IMM] == Fp::ZERO;
    (0..trace.height()).find(|&r| is_add(trace.row(r))).unwrap()
}

/// A copy of `m` with row r changed by `edit`.
fn with_row(m: &Matrix, r: usize, edit: impl FnOnce(&mut [Fp])) -> Matrix {
    let mut values: Vec<Fp> = (0..m.height()).flat_map(|i| m.row(i)).copied().collect();
    edit(&mut values[r * m.width()..][..m.width()]);
    Matrix::new(m.width(), values)
}

/// The tag of the unbalanced tuple in `prove`'s refusal of `trace`, for a run that exits 0, if it
/// refuses it for one.
fn unbalanced(air: &CpuAir, trace: &Matrix) -> Option<u32> {
    match prove(air, trace, &mut transcript(0)) {
        Err(ProveError::Bus { tuple }) => Some(tuple[0].to_u32()),
        _ => None,
    }
}

/// `verify`'s verdict on `prove_unchecked`'s proof of `trace`, for a run that exits 0.
fn unchecked(air: &CpuAir, trace: &Matrix) -> Result<(), VerifyError> {
    let proof = prove_unchecked(air, trace, &mut transcript(0));
    verify(air, trace.height(), &proof, &mut transcript(0))
}

#[test]
fn guests_prove_and_verify() {
    let [fib, gcd] = common::guests();
    let runs: [(&[u8], &[u32], u32); 2] = [(&fib, &[10], 55), (&gcd, &[1071, 462], 21)];
    for (bytes, input, result) in runs {
        let (_, execution, air, trace) = setup(bytes, input);
        assert_eq!(execution.journal(), [result]);
        assert_eq!(trace.height(), 1 << 14);
        let proof = prove(&air, &trace, &mut transcript(0)).unwrap();
        let verdict = verify(&air, trace.height(), &proof, &mut transcript(0));
        assert_eq!(verdict, Ok(()));
    }
}

#[test]
fn a_flipped_c_bit_fails_a_constraint() {
    let (.., air, trace) = fib10();
    let r = first_add(&trace);
    let bad = with_row(&trace, r, |row| row[cpu::C] = Fp::ONE - row[cpu::C]);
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
    let (.., air, trace) = fib10();
    let r = first_add(&trace);
    // Another nonzero register, so rd_zero stays right. No `eval` constraint reads rd, so only bus
    // tuples change: the fetch tuple, which the program table no longer supplies, and the rd
    // access's. FETCH is the least tag, so a FETCH tuple is reported.
    let rd = trace.row(r)[cpu::RD].to_u32();
    let bad = with_row(&trace, r, |row| row[cpu::RD] = Fp::from_u32(rd % 31 + 1));
    assert_eq!(unbalanced(&air, &bad), Some(cpu::FETCH));
    assert_eq!(unchecked(&air, &bad), Err(VerifyError::Zeta));
}

#[test]
fn a_wrong_rs1_value_fails_the_memory_bus() {
    let (_, mut execution, air, trace) = fib10();
    let cycle = &mut execution.cycles[first_add(&trace)];
    // rs1 reads a, one more than it holds, and rd, which isn't x0, gets c = a + v2.
    assert_ne!(cycle.rd.word, 0);
    let a = cycle.rs1.old.wrapping_add(1);
    (cycle.rs1.old, cycle.rs1.new, cycle.rd.new) = (a, a, a.wrapping_add(cycle.rs2.old));
    // The builder recomputes c, the carries and the flags from this a, so every `eval` constraint
    // holds, and the fetch, whose tuples come first, still balances. But the rs1 read consumes
    // (rs1, prev_ts, a), which no access produced.
    let bad = air.trace(&execution);
    assert_eq!(unbalanced(&air, &bad), Some(cpu::MEM));
    assert_eq!(unchecked(&air, &bad), Err(VerifyError::Zeta));
}

#[test]
fn swapped_x0_reads_fail_the_ordering() {
    let (.., air, trace) = fib10();
    // Row 0, `lui sp`, is ADD x0 + imm: it reads x0 as rs1 at ts 1, after init at 0, and as rs2 at
    // ts 2, after rs1.
    let row = trace.row(0);
    assert_eq!(row[cpu::RS1..=cpu::RS2], [Fp::ZERO; 2]);
    assert_eq!(row[cpu::PREV_TS..cpu::PREV_TS + 2], [Fp::ZERO, Fp::ONE]);
    // Swapped, rs1 consumes its own output, (0, 1, 0), and rs2 init, (0, 0, 0): the MEM multiset
    // is unchanged, and no `eval` constraint reads prev_ts. But rs1's prev_ts isn't below its ts:
    // the gaps are now −1 and 1, and with r = 0 they give q = −1/4 and 1/4, which no row supplies.
    // So FETCH and MEM balance, and [RANGE, 0] has lost row 0's two q = 0 lookups: it is the least
    // unbalanced tuple.
    let bad = with_row(&trace, 0, |row| row.swap(cpu::PREV_TS, cpu::PREV_TS + 1));
    let refused = prove(&air, &bad, &mut transcript(0)).err();
    let tuple = vec![Fp::from_u32(cpu::RANGE), Fp::ZERO];
    assert_eq!(refused, Some(ProveError::Bus { tuple }));
    assert_eq!(unchecked(&air, &bad), Err(VerifyError::Zeta));
}

#[test]
fn a_wrong_journal_fails() {
    let (image, _, honest, trace) = fib10();
    let wrong = CpuAir::new(&image, &[10], &[56], 0);
    // The trace is honest, and only constraints 254–255 read out. They hold on the header's row,
    // 4 in both claims, so the first to fail is 254 on the next, the payload word's row, where
    // fin = 55 but out = 56.
    let payload = abi::JOURNAL.start as usize / 4 + 1;
    let refused = prove(&wrong, &trace, &mut transcript(0)).err();
    let expected = ProveError::Constraint {
        row: payload,
        constraint: 254,
    };
    assert_eq!(refused, Some(expected));
    let proof = prove(&honest, &trace, &mut transcript(0)).unwrap();
    let verdict = verify(&wrong, trace.height(), &proof, &mut transcript(0));
    assert_eq!(verdict, Err(VerifyError::Zeta));
    // With fin forged to 56, 254 holds and the fetch still balances, but the final tuple consumes
    // (payload, fts, 56, 0), which no access produced: the guest's SW wrote 55.
    let forged = with_row(&trace, payload, |row| row[cpu::FIN] = Fp::from_u32(56));
    assert_eq!(unbalanced(&wrong, &forged), Some(cpu::MEM));
    assert_eq!(unchecked(&wrong, &forged), Err(VerifyError::Zeta));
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
    let air = CpuAir::new(&image, &[], &[], 7);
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
        let (.., air, trace) = setup(bytes, input);
        let start = Instant::now();
        let proof = prove(&air, &trace, &mut transcript(0)).unwrap();
        let proved = start.elapsed();
        let start = Instant::now();
        let verdict = verify(&air, trace.height(), &proof, &mut transcript(0));
        let verified = start.elapsed();
        assert_eq!(verdict, Ok(()));
        let (n, main, public) = (trace.height(), air.width(), air.public_columns().len());
        // A query's aux row has the aux width, A = 4(K + 1) for K helpers. `eval`'s constraints
        // are counted on zero rows, at any point off H, and the bus adds K + 2: the helpers', Z's
        // transition and is_first·Z.
        let aux = proof.queries[0][1].row.len();
        let zeros = vec![Fp::ZERO; main + public];
        let (row, sel) = (&zeros[..main], Selectors::<Fp>::at(n, Fp::GENERATOR));
        let constraints = air.eval(row, row, &zeros[main..], &sel).len() + aux / 4 + 1;
        let size = proof.to_bytes().len();
        println!(
            "{name}: n = {n}, {main} main, {public} public and {aux} aux columns, {constraints} \
             constraints, prove {proved:?}, verify {verified:?}, {size} bytes"
        );
    }
}
