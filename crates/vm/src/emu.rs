//! The emulator. `run` executes a program's `ProgramTable` rows, with the semantics the AIR
//! proves, and logs each memory access.
//!
//! The state is pc plus one 2¹⁴-word memory whose words 0–31 are the registers. Cycle c makes four
//! accesses, at timestamps 4c + 1 to 4c + 4: it reads rs1 and rs2, accesses RAM for LW and SW, and
//! writes rd, with 0 if rd is x0, so that x0 stays 0. Each access logs the word's old and new
//! values and the timestamp of its previous access, and `check_memory_log` checks this memory log
//! offline.
//!
//! A run halts at the EXIT ecall, or fails at the first error: input too long for its window, a pc
//! that isn't a code word's address (after a JALR, or falling off the end of the code), an Invalid
//! instruction, a misaligned load or store or one outside [0x1000, 0x10000), another ecall, or
//! too many cycles. `run_unguarded`, a test hook, also lets loads and stores reach below 0x1000.

use crate::decode::{Op, ProgramTable};
use crate::elf::ProgramImage;

/// A run takes at most 2²² − 1 cycles, because its trace has a row per cycle plus at least one row
/// after the halt, in at most 2²² rows.
const MAX_CYCLES: usize = (1 << 22) - 1;

/// One memory access: word `word` held `old`, last accessed at `prev_ts`, and holds `new` after
/// this access.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Access {
    /// The word's index in memory.
    pub word: u32,
    /// The timestamp of the word's previous access, 0 if there was none.
    pub prev_ts: u32,
    /// The word's value before the access.
    pub old: u32,
    /// The word's value after the access, `old` for a read.
    pub new: u32,
}

/// One cycle, its pc and its four accesses. Cycle c (counting from 0) accesses at ts = 4c + s.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cycle {
    /// The instruction's address.
    pub pc: u32,
    /// s = 1: the read of rs1.
    pub rs1: Access,
    /// s = 2: the read of rs2.
    pub rs2: Access,
    /// s = 3: LW's read or SW's write of RAM, and None for every other operation.
    pub ram: Option<Access>,
    /// s = 4: the write of rd.
    pub rd: Access,
}

/// A run to the EXIT ecall: its exit code, memory at its start and end, and its cycles.
pub struct Execution {
    /// The exit status, a0 at the EXIT ecall.
    pub exit_code: u32,
    /// Memory at timestamp 0: the image, with the input window filled.
    pub init: Box<[u32; abi::WORDS]>,
    /// The cycles in order, the last one the EXIT ecall.
    pub cycles: Vec<Cycle>,
    /// Each word's final value.
    pub fin: Box<[u32; abi::WORDS]>,
    /// The timestamp of each word's last access, 0 if it was never accessed.
    pub fts: Box<[u32; abi::WORDS]>,
}

impl Execution {
    /// The journal, read from `fin` as the SDK's `journal()` reads it: the payload words covering
    /// the header's byte length, clamped to the window's capacity.
    pub fn journal(&self) -> &[u32] {
        let header = abi::JOURNAL.start as usize / 4;
        let len = (self.fin[header].div_ceil(4) as usize).min(abi::capacity(&abi::JOURNAL));
        &self.fin[header + 1..][..len]
    }
}

/// Why a run failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The input is longer than the input window's 1023 payload words.
    InputTooLong,
    /// pc isn't the address of a code word.
    Fetch { pc: u32 },
    /// The code word at pc, `word`, is Invalid.
    Invalid { pc: u32, word: u32 },
    /// The LW or SW at pc addresses `addr`, which isn't a multiple of 4 in [0x1000, 0x10000), or
    /// in [0, 0x10000) for `run_unguarded`.
    Address { pc: u32, addr: u32 },
    /// The ecall at pc has a7 ≠ EXIT.
    Ecall { pc: u32, a7: u32 },
    /// The run reached 2²² − 1 cycles without halting.
    CycleLimit,
}

/// Runs `image` with `input` in the input window, until the EXIT ecall or the first error.
pub fn run(image: &ProgramImage, input: &[u32]) -> Result<Execution, Error> {
    execute(image, input, true)
}

/// `run` with the guard switched off: LW and SW may address any word-aligned byte below 0x10000,
/// the registers and the guard included. It exists only for the address-pin attack test, and is
/// `pub` because cargo features are banned. The AIR can't prove a run that addresses below 0x1000.
pub fn run_unguarded(image: &ProgramImage, input: &[u32]) -> Result<Execution, Error> {
    execute(image, input, false)
}

/// `run`, with LW and SW addresses word-aligned and below 0x10000, and if `guarded`, at least
/// 0x1000.
fn execute(image: &ProgramImage, input: &[u32], guarded: bool) -> Result<Execution, Error> {
    use Op::*;
    let lowest = if guarded { abi::RAM.start } else { 0 };
    let init = initial_memory(image, input).ok_or(Error::InputTooLong)?;
    let table = ProgramTable::new(image);
    let mut mem = Memory {
        value: init.clone(),
        ts: Box::new([0; abi::WORDS]),
    };
    let (mut pc, mut cycles) = (image.entry, Vec::new());
    loop {
        if cycles.len() == MAX_CYCLES {
            return Err(Error::CycleLimit);
        }
        if pc % 4 != 0 || !table.code.contains(&pc) {
            return Err(Error::Fetch { pc });
        }
        let Some(ins) = table.rows[(pc - table.code.start) as usize / 4] else {
            let word = image.words[pc as usize / 4];
            return Err(Error::Invalid { pc, word });
        };
        let ts = 4 * cycles.len() as u32;
        let rs1 = mem.access(ins.rs1, ts + 1, None);
        let rs2 = mem.access(ins.rs2, ts + 2, None);
        let (a, b) = (rs1.old, if ins.b_imm { ins.imm } else { rs2.old });
        let (lt, ltu, fall) = ((a as i32) < (b as i32), a < b, pc.wrapping_add(4));
        let branch = |taken| (0, if taken { ins.imm } else { fall });
        let mut ram = None;
        // rd's value before the rd_zero mask, and the next pc.
        let (value, next) = match ins.op {
            Add => (a.wrapping_add(b), fall),
            Sub => (a.wrapping_sub(b), fall),
            Sll => (a << (b & 31), fall),
            Slt => (u32::from(lt), fall),
            Sltu => (u32::from(ltu), fall),
            Xor => (a ^ b, fall),
            Srl => (a >> (b & 31), fall),
            Sra => (((a as i32) >> (b & 31)) as u32, fall),
            Or => (a | b, fall),
            And => (a & b, fall),
            Beq => branch(a == b),
            Bne => branch(a != b),
            Blt => branch(lt),
            Bge => branch(!lt),
            Bltu => branch(ltu),
            Bgeu => branch(!ltu),
            Jal => (fall, ins.imm),
            Jalr => (fall, a.wrapping_add(b) & !1),
            Lw | Sw => {
                let addr = a.wrapping_add(b);
                if addr % 4 != 0 || !(lowest..abi::JOURNAL.end).contains(&addr) {
                    return Err(Error::Address { pc, addr });
                }
                let access = mem.access(addr / 4, ts + 3, (ins.op == Sw).then_some(rs2.old));
                ram = Some(access);
                (access.old, fall)
            }
            Ecall if a == abi::EXIT => (0, fall),
            Ecall => return Err(Error::Ecall { pc, a7: a }),
        };
        let rd = mem.access(ins.rd, ts + 4, Some(if ins.rd_zero() { 0 } else { value }));
        cycles.push(Cycle {
            pc,
            rs1,
            rs2,
            ram,
            rd,
        });
        if ins.op == Ecall {
            let (fin, fts) = (mem.value, mem.ts);
            return Ok(Execution {
                exit_code: rs2.old,
                init,
                cycles,
                fin,
                fts,
            });
        }
        pc = next;
    }
}

/// Checks an execution's memory log offline. Every access must come after its word's previous
/// one, prev_ts < ts, and two multisets of (word, ts, value) must be equal: init ⊎ produced, of
/// (w, 0, init[w]) for every word w and (word, ts, new) for every access, and consumed ⊎ final, of
/// (word, prev_ts, old) for every access and (w, fts[w], fin[w]) for every w.
pub fn check_memory_log(execution: &Execution) -> bool {
    let (mut produced, mut consumed) = (Vec::new(), Vec::new());
    for w in 0..abi::WORDS {
        produced.push((w as u32, 0, execution.init[w]));
        consumed.push((w as u32, execution.fts[w], execution.fin[w]));
    }
    for (c, cycle) in execution.cycles.iter().enumerate() {
        let accesses = [Some(cycle.rs1), Some(cycle.rs2), cycle.ram, Some(cycle.rd)];
        for (s, access) in (1..).zip(accesses) {
            let Some(access) = access else { continue };
            let ts = 4 * c as u32 + s;
            if access.prev_ts >= ts {
                return false;
            }
            produced.push((access.word, ts, access.new));
            consumed.push((access.word, access.prev_ts, access.old));
        }
    }
    produced.sort();
    consumed.sort();
    produced == consumed
}

/// Memory at timestamp 0: the image, with the input window's header set to the input's byte
/// length, 4·len, and the input after it. None if the input doesn't fit the window.
pub(crate) fn initial_memory(
    image: &ProgramImage,
    input: &[u32],
) -> Option<Box<[u32; abi::WORDS]>> {
    if input.len() > abi::capacity(&abi::INPUT) {
        return None;
    }
    let mut init = image.words.clone();
    let header = abi::INPUT.start as usize / 4;
    init[header] = 4 * input.len() as u32;
    init[header + 1..][..input.len()].copy_from_slice(input);
    Some(init)
}

/// Memory as a last-access table: each word's value and the timestamp of its last access.
struct Memory {
    value: Box<[u32; abi::WORDS]>,
    ts: Box<[u32; abi::WORDS]>,
}

impl Memory {
    /// Accesses `word` at timestamp `ts`: a write of `new`, or a read if it's None.
    fn access(&mut self, word: u32, ts: u32, new: Option<u32>) -> Access {
        let w = word as usize;
        let (prev_ts, old) = (self.ts[w], self.value[w]);
        let new = new.unwrap_or(old);
        (self.value[w], self.ts[w]) = (new, ts);
        Access {
            word,
            prev_ts,
            old,
            new,
        }
    }
}
