//! The guest ABI, shared by the guest SDK and the host: the memory map and the ecall numbers.
//!
//! Memory is 64 KiB, word-addressed: 2¹⁴ words, the one at byte address a being word a / 4.
//! By byte address:
//!
//! - [0, 0x80): registers x0–x31, as words 0–31. Loads and stores can't reach them.
//! - [0x80, 0x1000): an unmapped guard.
//! - [0x1000, 0xE000): program RAM, with the stack top at 0xE000.
//! - [0xE000, 0xF000): the input window.
//! - [0xF000, 0x10000): the journal window.
//!
//! Each window holds its payload's byte length in word 0, then the payload words.
//!
//! An ecall's number is in a7. EXIT = 93 is the only one: it halts with the exit status in a0.

#![no_std]

use core::ops::Range;

/// The number of words of memory.
pub const WORDS: usize = 1 << 14;

/// Program RAM: code, data and the stack.
pub const RAM: Range<u32> = 0x1000..0xE000;

/// The stack pointer's initial value, the end of RAM; the stack grows down.
pub const STACK_TOP: u32 = RAM.end;

/// The input window, which the host fills before the guest starts.
pub const INPUT: Range<u32> = 0xE000..0xF000;

/// The journal window, where the guest commits its public output.
pub const JOURNAL: Range<u32> = 0xF000..0x1_0000;

/// The number of payload words `window` can hold: all its words but the header.
pub fn capacity(window: &Range<u32>) -> usize {
    ((window.end - window.start) / 4 - 1) as usize
}

/// The ecall that halts the guest with the exit status in a0.
pub const EXIT: u32 = 93;
