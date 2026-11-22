//! The zkVM end to end. `vm::prove` proves fib(10) and gcd(1071, 462) on 2¹⁴ rows, with their
//! runs' public values, and `vm::verify` accepts both proofs.
//!
//! Then the attack gallery, on fib(10) unless stated. Each cheat fails `vm::verify` with the error
//! it asserts, and each has an honest twin that verifies.
//! - A false statement: the honest proof, claimed for output [56], exit code 1 or input [11], or
//!   for gcd's ELF. The verifier's transcript absorbs a different statement, so its ζ differs,
//!   and the proof's values at the prover's ζ fail at the verifier's: Zeta. They would fail at ζ
//!   even if the transcript skipped the statement, as the verifier builds the AIR from the claim.
//!   The absorb stops a prover from choosing the claim after seeing ζ, which no replay tests.
//! - A false trace: a flipped ALU bit, a changed instruction field, a stale register read, a read
//!   from the future, and a store to a register. `forge`, a cheating prover, runs the protocol on
//!   it from `vm::transcript`, without the pre-check, which names the check it fails. A trace that
//!   fails a check makes the quotient no polynomial, so the forged one, cut to degree < 2n,
//!   disagrees with the constraints at ζ: Zeta. The twin is the forge of the honest trace, or for
//!   the store, the proof of the same program storing to RAM.
//! - A tampered proof: one change to each section, then a bit flipped every 4099 bytes of its
//!   encoding.
//!
//! An ignored bench prints the cycles, n, the prove and verify times and the proof size of
//! fib(10), gcd(1071, 462), fib(4000) and fib(8000).

mod common;

use field::Fp;
use poly::Matrix;
use stark::prover::{ProveError, prove, prove_unchecked};
use stark::transcript::Transcript;
use stark::verifier::VerifyError::{Malformed, Opening, Zeta};
use std::time::Instant;
use vm::VerifyError::{self, Stark};
use vm::cpu::{self, CpuAir};
use vm::decode::Op;
use vm::elf::{self, ProgramImage};
use vm::emu::{self, Access, Execution};
use vm::{Proof, Public};

/// A guest's run on `input`, the AIR of the run's statement, its trace, and the statement's public
/// values.
fn setup(elf: &[u8], input: &[u32]) -> (Execution, CpuAir, Matrix, Public) {
    let image = elf::load(elf).unwrap();
    let execution = emu::run(&image, input).unwrap();
    let public = Public {
        input: input.to_vec(),
        output: execution.journal().to_vec(),
        exit_code: execution.exit_code,
    };
    let air = CpuAir::new(&image, &public.input, &public.output, public.exit_code);
    let trace = air.trace(&execution);
    (execution, air, trace, public)
}

/// A cheating prover's proof of `trace`, which needn't satisfy the AIR, for the ELF's run to
/// `public`: `vm::prove`'s transcript and protocol, without its pre-check.
fn forge(elf: &[u8], public: &Public, trace: &Matrix) -> Proof {
    let image = elf::load(elf).unwrap();
    let air = CpuAir::new(&image, &public.input, &public.output, public.exit_code);
    let log_n = trace.height().ilog2();
    let stark = prove_unchecked(&air, trace, &mut vm::transcript(&image, log_n, public));
    Proof { log_n, stark }
}

/// `vm::verify`'s verdicts on the forged proofs of `honest`, the twin, and of `bad`, the cheat.
fn verdicts(
    elf: &[u8],
    public: &Public,
    honest: &Matrix,
    bad: &Matrix,
) -> [Result<(), VerifyError>; 2] {
    [honest, bad].map(|trace| vm::verify(elf, public, &forge(elf, public, trace)))
}

/// The pre-check's refusal of `trace`, if it refuses it. `prove` runs it before it touches the
/// transcript.
fn refusal(air: &CpuAir, trace: &Matrix) -> Option<ProveError> {
    prove(air, trace, &mut Transcript::new()).err()
}

/// The refusal that names an unbalanced bus tuple, `tag` then `values`.
fn bus(tag: u32, values: &[Fp]) -> Option<ProveError> {
    let tuple = [&[Fp::from_u32(tag)][..], values].concat();
    Some(ProveError::Bus { tuple })
}

/// A copy of `m` with row r changed by `edit`. A `Matrix` has no setter, so it is rebuilt from
/// its rows.
fn with_row(m: &Matrix, r: usize, edit: impl FnOnce(&mut [Fp])) -> Matrix {
    let mut values: Vec<Fp> = (0..m.height()).flat_map(|i| m.row(i)).copied().collect();
    edit(&mut values[r * m.width()..][..m.width()]);
    Matrix::new(m.width(), values)
}

/// Whether a trace row runs a register-register `add`: op is Add's op + 1, and b_imm is 0.
fn is_add(row: &[Fp]) -> bool {
    row[cpu::OP] == Fp::from_u32(Op::Add as u32 + 1) && row[cpu::B_IMM] == Fp::ZERO
}

/// The first row that runs a register-register `add`. In fib, row 9, `add a2, a0, a1`.
fn first_add(trace: &Matrix) -> usize {
    (0..trace.height()).find(|&r| is_add(trace.row(r))).unwrap()
}

/// Adds 1 to x.
fn bump(x: &mut Fp) {
    *x = *x + Fp::ONE;
}

/// A minimal ELF32 RISC-V executable of `code`, which `elf::load` accepts: the header, one
/// PT_LOAD program header, and the code words from byte 84, loaded R|X at the entry, 0x1000.
fn elf_of(code: &[u32]) -> Vec<u8> {
    let half = |xs: &[u16]| xs.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
    let word = |xs: &[u32]| xs.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
    let size = 4 * code.len() as u32;
    [
        // e_ident: the magic, class 1 (ELF32), data 1 (little-endian), version 1, then zeros.
        &b"\x7fELF\x01\x01\x01"[..],
        &[0; 9],
        // e_type 2 (EXEC) and e_machine 243 (RISC-V); e_version, e_entry, e_phoff, e_shoff and
        // e_flags; e_ehsize, e_phentsize, e_phnum, e_shentsize, e_shnum and e_shstrndx.
        &half(&[2, 243]),
        &word(&[1, 0x1000, 52, 0, 0]),
        &half(&[52, 32, 1, 0, 0, 0]),
        // At byte 52: p_type PT_LOAD, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_flags
        // R|X and p_align.
        &word(&[1, 84, 0x1000, 0x1000, size, size, 5, 4]),
        &word(code),
    ]
    .concat()
}

#[test]
fn guests_prove_and_verify() {
    let [fib, gcd] = common::guests();
    let runs: [(&[u8], &[u32], u32); 2] = [(&fib, &[10], 55), (&gcd, &[1071, 462], 21)];
    for (elf, input, result) in runs {
        let (public, proof) = vm::prove(elf, input).unwrap();
        let expected = Public {
            input: input.to_vec(),
            output: vec![result],
            exit_code: 0,
        };
        assert_eq!(public, expected);
        assert_eq!(proof.log_n, 14);
        assert_eq!(vm::verify(elf, &public, &proof), Ok(()));
    }
}

#[test]
fn the_transcript_binds_the_statement() {
    // A replayed proof fails at ζ even if the transcript skips the statement, as the verifier
    // builds the AIR from the claim. What the absorb stops is a prover choosing the claim after
    // seeing ζ, which no replay can show, so this pins the absorb itself: changing any one part
    // of the statement, or moving a word between the input and the output, changes the first
    // challenge.
    let [fib, gcd] = common::guests().map(|bytes| elf::load(&bytes).unwrap());
    let public = Public {
        input: vec![10],
        output: vec![55],
        exit_code: 0,
    };
    let first = |image: &ProgramImage, log_n, public: &Public| {
        vm::transcript(image, log_n, public).challenge_fp4()
    };
    let changed = |edit: fn(&mut Public)| {
        let mut changed = public.clone();
        edit(&mut changed);
        first(&fib, 14, &changed)
    };
    let honest = first(&fib, 14, &public);
    let others = [
        first(&gcd, 14, &public),
        first(&fib, 15, &public),
        changed(|p| p.input = vec![11]),
        changed(|p| p.output = vec![56]),
        changed(|p| p.exit_code = 1),
        changed(|p| (p.input, p.output) = (vec![10, 55], vec![])),
    ];
    for (k, other) in others.into_iter().enumerate() {
        assert_ne!(other, honest, "change {k}");
    }
}

#[test]
fn a_wrong_output_fails() {
    let [fib, _] = common::guests();
    let (public, proof) = vm::prove(&fib, &[10]).unwrap();
    assert_eq!(vm::verify(&fib, &public, &proof), Ok(()));
    // The lengths depend on the AIR's widths alone, so they pass. But the statement differs, so ζ
    // does, and the proof's values at the prover's ζ fail at the verifier's.
    let wrong = Public {
        output: vec![56],
        ..public
    };
    assert_eq!(vm::verify(&fib, &wrong, &proof), Err(Stark(Zeta)));
}

#[test]
fn a_wrong_exit_code_fails() {
    let [fib, _] = common::guests();
    let (public, proof) = vm::prove(&fib, &[10]).unwrap();
    assert_eq!(vm::verify(&fib, &public, &proof), Ok(()));
    // As with the output, the statement differs, so ζ does, and the check at ζ fails.
    let wrong = Public {
        exit_code: 1,
        ..public
    };
    assert_eq!(vm::verify(&fib, &wrong, &proof), Err(Stark(Zeta)));
}

#[test]
fn a_replayed_proof_fails() {
    let [fib, gcd] = common::guests();
    let (public, proof) = vm::prove(&fib, &[10]).unwrap();
    assert_eq!(vm::verify(&fib, &public, &proof), Ok(()));
    // Another input, or another program, whose identity the transcript absorbs: either way the
    // statement differs, so ζ does, and the check at ζ fails.
    let replayed = Public {
        input: vec![11],
        ..public.clone()
    };
    assert_eq!(vm::verify(&fib, &replayed, &proof), Err(Stark(Zeta)));
    assert_eq!(vm::verify(&gcd, &public, &proof), Err(Stark(Zeta)));
}

#[test]
fn a_flipped_alu_bit_fails() {
    let [fib, _] = common::guests();
    let (.., air, trace, public) = setup(&fib, &[10]);
    let r = first_add(&trace);
    let bad = with_row(&trace, r, |row| row[cpu::C] = Fp::ONE - row[cpu::C]);
    // c₀ is still a bit, and row r − 1 reads only clk, active and pc from row r. Constraints
    // 0–163 read c only for booleanity, so the first to fail is the first that reads its value:
    // 164, the adder's low limb.
    let expected = ProveError::Constraint {
        row: r,
        constraint: 164,
    };
    assert_eq!(refusal(&air, &bad), Some(expected));
    let twin_and_cheat = verdicts(&fib, &public, &trace, &bad);
    assert_eq!(twin_and_cheat, [Ok(()), Err(Stark(Zeta))]);
}

#[test]
fn a_changed_instruction_field_fails() {
    let [fib, _] = common::guests();
    let (.., air, trace, public) = setup(&fib, &[10]);
    let r = first_add(&trace);
    // Another nonzero register, so rd_zero stays right. No `eval` constraint reads rd, so only
    // bus tuples change: the row's fetch, and its rd access's. FETCH is the least tag, and of its
    // two unbalanced tuples, the least is the honest one, which the program table still supplies
    // but no row fetches.
    let rd = trace.row(r)[cpu::RD].to_u32();
    let bad = with_row(&trace, r, |row| row[cpu::RD] = Fp::from_u32(rd % 31 + 1));
    let honest = &trace.row(r)[cpu::PC..=cpu::RD_ZERO];
    assert_eq!(refusal(&air, &bad), bus(cpu::FETCH, honest));
    let twin_and_cheat = verdicts(&fib, &public, &trace, &bad);
    assert_eq!(twin_and_cheat, [Ok(()), Err(Stark(Zeta))]);
}

#[test]
fn a_stale_register_read_fails() {
    let [fib, _] = common::guests();
    let (mut execution, air, trace, public) = setup(&fib, &[10]);
    // The first register-register `add`, cycle r, whose rs1 read follows the rd write of a cycle
    // w, at ts 4w + 4, that changed the register. In fib, r = 9, `add a2, a0, a1`, and w = 7,
    // `slli a0, a0, 2`, which turned a0 from 1 into 4.
    let cycles = &execution.cycles;
    let (r, w) = (0..cycles.len())
        .find_map(|r| {
            let ts = cycles[r].rs1.prev_ts as usize;
            let w = (ts > 0 && ts.is_multiple_of(4)).then(|| ts / 4 - 1)?;
            let changed = cycles[w].rd.old != cycles[w].rd.new;
            (is_add(trace.row(r)) && changed).then_some((r, w))
        })
        .unwrap();
    assert_eq!((r, w), (9, 7));
    // The read returns the value from before w's write, and rd, which isn't x0, gets it plus v2,
    // so the ALU stays consistent.
    let Access {
        word, prev_ts, old, ..
    } = execution.cycles[w].rd;
    let cycle = &mut execution.cycles[r];
    assert_ne!(cycle.rd.word, 0);
    (cycle.rs1.prev_ts, cycle.rs1.old, cycle.rs1.new) = (prev_ts, old, old);
    cycle.rd.new = old.wrapping_add(cycle.rs2.old);
    let bad = air.trace(&execution);
    // The builder recomputes c, the carries and the gaps from the record, so every `eval`
    // constraint and the fetch hold. The stale tuple is in the past, so the ordering holds too.
    // But w's write already consumed it, and it has one producer. Consumed twice, it is the least
    // unbalanced tuple, before a0's later ones and a2's.
    let stale = [word, prev_ts, old & 0xFFFF, old >> 16].map(Fp::from_u32);
    assert_eq!(refusal(&air, &bad), bus(cpu::MEM, &stale));
    let twin_and_cheat = verdicts(&fib, &public, &trace, &bad);
    assert_eq!(twin_and_cheat, [Ok(()), Err(Stark(Zeta))]);
}

#[test]
fn a_future_read_fails() {
    let [fib, _] = common::guests();
    let (.., air, trace, public) = setup(&fib, &[10]);
    // Row 0, `lui sp`, is ADD x0 + imm: it reads x0 as rs1 at ts 1, after init at 0, and as rs2
    // at ts 2, after rs1.
    let row = trace.row(0);
    assert_eq!(row[cpu::RS1..=cpu::RS2], [Fp::ZERO; 2]);
    assert_eq!(row[cpu::PREV_TS..cpu::PREV_TS + 2], [Fp::ZERO, Fp::ONE]);
    // Swapped, rs1 consumes its own output, (x0, 1, 0), and rs2 the initial (x0, 0, 0): the MEM
    // tuples balance, and no `eval` constraint reads prev_ts. Only the ordering fails: the gaps
    // are −1 and 1, which with r = 0 give q = −1/4 and 1/4, which no row supplies. So the least
    // unbalanced tuple is [RANGE, 0], which has lost row 0's two lookups.
    let bad = with_row(&trace, 0, |row| row.swap(cpu::PREV_TS, cpu::PREV_TS + 1));
    assert_eq!(refusal(&air, &bad), bus(cpu::RANGE, &[Fp::ZERO]));
    let twin_and_cheat = verdicts(&fib, &public, &trace, &bad);
    assert_eq!(twin_and_cheat, [Ok(()), Err(Stark(Zeta))]);
}

#[test]
fn a_store_to_a_register_fails() {
    // The words are checked against LLVM's assembler.
    let cheat = [
        0x0000_02b7, // 1000 lui t0, 0x0
        0x0070_0513, // 1004 addi a0, zero, 7
        0x04a2_a023, // 1008 sw a0, 0x40(t0)
        0x05d0_0893, // 100c addi a7, zero, 93
        0x0008_0513, // 1010 addi a0, a6, 0
        0x0000_0073, // 1014 ecall
    ];
    let mut twin = cheat;
    twin[0] = 0x0000_22b7; // lui t0, 0x2
    let (cheat, twin) = (elf_of(&cheat), elf_of(&twin));
    // Neither reads input or writes the journal.
    let claim = |exit_code| Public {
        input: vec![],
        output: vec![],
        exit_code,
    };
    // The twin stores to RAM at 0x2040, so a6 is still 0 when a0 takes it as the exit code.
    let (public, proof) = vm::prove(&twin, &[]).unwrap();
    assert_eq!(public, claim(0));
    assert_eq!(vm::verify(&twin, &public, &proof), Ok(()));
    // The cheat stores to byte 0x40, word 16, which is x16, a6. The guard refuses it, but without
    // the guard the store really overwrites a6, so the run exits 7 with a consistent memory log.
    let image = elf::load(&cheat).unwrap();
    let guard = emu::Error::Address {
        pc: 0x1008,
        addr: 0x40,
    };
    assert_eq!(emu::run(&image, &[]).err(), Some(guard));
    let execution = emu::run_unguarded(&image, &[]).unwrap();
    assert_eq!((execution.exit_code, execution.fin[16]), (7, 7));
    assert!(emu::check_memory_log(&execution));
    let public = claim(7);
    let air = CpuAir::new(&image, &[], &[], 7);
    let trace = air.trace(&execution);
    // The trace records the run, so rows 0 and 1 hold, and the memory bus would balance, as the
    // log does. But on row 2, the SW, c = 0x40 has c₁₂…c₁₅ all 0, so no guard_inv satisfies
    // constraint 239, the address guard, (c₁₂ + c₁₃ + c₁₄ + c₁₅)·guard_inv = 1. The SW's earlier
    // constraints hold, as 0x40 is word-aligned and below 2¹⁶.
    let expected = ProveError::Constraint {
        row: 2,
        constraint: 239,
    };
    assert_eq!(refusal(&air, &trace), Some(expected));
    let forged = forge(&cheat, &public, &trace);
    assert_eq!(vm::verify(&cheat, &public, &forged), Err(Stark(Zeta)));
}

#[test]
fn flipped_proof_bytes_fail() {
    let [fib, _] = common::guests();
    let (public, proof) = vm::prove(&fib, &[10]).unwrap();
    // log₂ n = 13 is below the range `vm::verify` accepts. 15 is in it, but the transcript
    // absorbs it, so ζ differs, as do the selectors and Z_H at ζ.
    for (log_n, error) in [(13, Malformed), (15, Zeta)] {
        let bad = Proof {
            log_n,
            ..proof.clone()
        };
        assert_eq!(vm::verify(&fib, &public, &bad), Err(Stark(error)));
    }
    // One change to each section of the STARK proof, in its order, with the error it gets.
    let edits: [(fn(&mut stark::prover::Proof), _); 15] = [
        // Each root is absorbed before ζ is drawn, so ζ differs.
        (|s| s.roots[0][0] ^= 1, Zeta),
        (|s| s.roots[1][0] ^= 1, Zeta),
        (|s| s.roots[2][0] ^= 1, Zeta),
        // Column 0 is clk, which the constraints read at ζ, and the transition at ζω too.
        (|s| bump(&mut s.zeta[0].0[0]), Zeta),
        (|s| bump(&mut s.zeta_next[0].0[0]), Zeta),
        // The rest is checked after ζ. FRI absorbs its roots and final value before it draws its
        // queries, and opens each layer under its root.
        (|s| s.fri.roots[0][0] ^= 1, Opening),
        (|s| bump(&mut s.fri.final_value.0[0]), Opening),
        (|s| bump(&mut s.fri.queries[0][0].pair[0].0[0]), Opening),
        (|s| s.fri.queries[0][0].path[0][0] ^= 1, Opening),
        // Each trace row is opened under its tree's root: main, aux, then quotient.
        (|s| bump(&mut s.queries[0][0].row[0]), Opening),
        (|s| s.queries[0][0].path[0][0] ^= 1, Opening),
        (|s| bump(&mut s.queries[0][1].row[0]), Opening),
        (|s| s.queries[0][1].path[0][0] ^= 1, Opening),
        (|s| bump(&mut s.queries[0][2].row[0]), Opening),
        (|s| s.queries[0][2].path[0][0] ^= 1, Opening),
    ];
    for (k, (edit, error)) in edits.into_iter().enumerate() {
        let mut bad = proof.clone();
        edit(&mut bad.stark);
        let verdict = vm::verify(&fib, &public, &bad);
        assert_eq!(verdict, Err(Stark(error)), "edit {k}");
    }

    // The bytes parse back to the proof. With bit 0 of any one of every 4099th byte flipped, they
    // don't parse, or the proof they give fails.
    let (bytes, log_n) = (proof.stark.to_bytes(), proof.log_n);
    let parse = stark::prover::Proof::from_bytes;
    assert_eq!(parse(&bytes), Some(proof.stark.clone()));
    let fails = |stark| vm::verify(&fib, &public, &Proof { log_n, stark }).is_err();
    for i in (0..bytes.len()).step_by(4099) {
        let mut flipped = bytes.clone();
        flipped[i] ^= 1;
        assert!(parse(&flipped).is_none_or(fails), "byte {i}");
    }
    // Every change was to a copy: the honest proof still verifies.
    assert_eq!(vm::verify(&fib, &public, &proof), Ok(()));
}

#[test]
#[ignore = "bench: cargo test -p vm --release --test zkvm -- --ignored --nocapture"]
fn bench() {
    let [fib, gcd] = common::guests();
    let runs: [(&str, &[u8], &[u32]); 4] = [
        ("fib(10)", &fib, &[10]),
        ("gcd(1071, 462)", &gcd, &[1071, 462]),
        ("fib(4000)", &fib, &[4000]),
        ("fib(8000)", &fib, &[8000]),
    ];
    for (name, elf, input) in runs {
        let execution = emu::run(&elf::load(elf).unwrap(), input).unwrap();
        let cycles = execution.cycles.len();
        let start = Instant::now();
        let (public, proof) = vm::prove(elf, input).unwrap();
        let proved = start.elapsed();
        let start = Instant::now();
        let verdict = vm::verify(elf, &public, &proof);
        let verified = start.elapsed();
        assert_eq!(verdict, Ok(()));
        let (n, size) = (1 << proof.log_n, proof.stark.to_bytes().len());
        println!(
            "{name}: {cycles} cycles, n = {n}, prove {proved:?}, verify {verified:?}, {size} \
             bytes"
        );
    }
}
