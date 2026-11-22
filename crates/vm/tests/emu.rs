//! The emulator runs fib and gcd to their journals with consistent memory logs, the log check
//! rejects a corrupted value and an out-of-order timestamp, and MUL, which is outside the ISA,
//! stops a run cleanly.

mod common;

use vm::elf::{self, ProgramImage};
use vm::emu::{Error, check_memory_log, run};

#[test]
fn guests_run_to_their_journals() {
    let [fib, gcd] = common::guests().map(|bytes| elf::load(&bytes).unwrap());
    let runs: [(&ProgramImage, &[u32], u32); 3] = [
        (&fib, &[10], 55),
        (&fib, &[1000], 1556111435),
        (&gcd, &[1071, 462], 21),
    ];
    for (image, input, result) in runs {
        let execution = run(image, input).unwrap();
        assert_eq!(execution.exit_code, 0);
        assert_eq!(execution.journal(), [result]);
        assert!(check_memory_log(&execution));
    }
}

#[test]
fn corrupted_logs_fail() {
    let [fib, _] = common::guests();
    let image = elf::load(&fib).unwrap();
    let fib10 = || run(&image, &[10]).unwrap();
    assert!(check_memory_log(&fib10()));

    // The halting ECALL reads a0 as 9, so a consumed tuple has no producer.
    let mut execution = fib10();
    let ecall = execution.cycles.last_mut().unwrap();
    (ecall.rs2.old, ecall.rs2.new) = (9, 9);
    assert!(!check_memory_log(&execution));

    // The ordering cheat: the first cycle that reads x0 twice swaps the two reads' prev_ts. The
    // multisets still balance, but rs1's prev_ts is its own ts.
    let mut execution = fib10();
    let cycle = execution
        .cycles
        .iter_mut()
        .find(|c| c.rs1.word == 0 && c.rs2.word == 0)
        .unwrap();
    std::mem::swap(&mut cycle.rs1.prev_ts, &mut cycle.rs2.prev_ts);
    assert!(!check_memory_log(&execution));
}

#[test]
fn mul_errors_cleanly() {
    let mut words = Box::new([0; abi::WORDS]);
    words[0x1000 / 4] = 0x0060_0513; // addi a0, zero, 6
    words[0x1004 / 4] = 0x02a5_0533; // mul a0, a0, a0
    let image = ProgramImage {
        entry: 0x1000,
        words,
        code: 0x1000..0x1008,
    };
    let invalid = Error::Invalid {
        pc: 0x1004,
        word: 0x02a5_0533,
    };
    assert_eq!(run(&image, &[]).err(), Some(invalid));
}
