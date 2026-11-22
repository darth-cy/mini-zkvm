//! The guest SDK: `entry!`, crt0, input and journal access, `exit` and the panic handler. `link.x`
//! places the program in RAM.
//!
//! crt0 (`_start`) sets the stack pointer, calls the guest's `main` and exits with its status. It
//! doesn't zero .bss, because VM memory starts at zero. A panic exits with status 101.
//!
//! The ISA has word loads and stores only, so every copy here is a loop of volatile word
//! accesses: LLVM never turns those into a call to `memcpy`, whose byte paths the ISA lacks.

#![no_std]

use abi::{EXIT, INPUT, JOURNAL, STACK_TOP};
use core::arch::{asm, global_asm};
use core::ops::Range;
use core::ptr::{read_volatile, write_volatile};

/// `entry!(main)` makes the guest's `fn main() -> i32` the program: it defines `__guest_main`,
/// which crt0 calls, and whose result is the exit status.
#[macro_export]
macro_rules! entry {
    ($main:path) => {
        #[unsafe(no_mangle)]
        extern "C" fn __guest_main() -> i32 {
            $main()
        }
    };
}

// crt0. link.x puts .text.init first in RAM, so `_start` is at the start of RAM.
global_asm!(
    ".section .text.init, \"ax\", @progbits",
    ".globl _start",
    "_start:",
    "li sp, {stack_top}",
    "call __guest_main",
    "li a7, {exit}",
    "ecall",
    stack_top = const STACK_TOP,
    exit = const EXIT,
);

/// Halts the guest with exit status `code`.
///
/// The ecall never returns, but it isn't marked `options(noreturn)`: LLVM would follow it with a
/// trap for `unreachable`, which on RISC-V is `unimp`, a CSR instruction outside RV32I. The loop
/// back to the ecall is never taken.
pub fn exit(code: i32) -> ! {
    loop {
        // SAFETY: the EXIT ecall reads a7 and a0 and halts the VM.
        unsafe { asm!("ecall", in("a7") EXIT, in("a0") code) };
    }
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    exit(101)
}

/// The number of payload words `window` can hold: all its words but the header.
fn capacity(window: &Range<u32>) -> usize {
    ((window.end - window.start) / 4 - 1) as usize
}

/// The payload of `window`: the words after its header, as many as cover the header's byte
/// length, clamped to the window.
///
/// # Safety
///
/// Nothing may write the words of the returned slice, ever.
unsafe fn payload(window: &Range<u32>) -> &'static [u32] {
    let header = window.start as *const u32;
    // SAFETY: the header is an aligned word of mapped memory.
    let bytes = unsafe { read_volatile(header) };
    let len = (bytes.div_ceil(4) as usize).min(capacity(window));
    // SAFETY: the `len` words after the header lie in the window, which is aligned and mapped, and
    // the caller ensures nothing writes them.
    unsafe { core::slice::from_raw_parts(header.add(1), len) }
}

/// The public input: the payload of the input window.
pub fn public_input() -> &'static [u32] {
    // SAFETY: nothing ever writes the input window; the host fills it before the guest starts.
    unsafe { payload(&INPUT) }
}

/// Copies the first min(`buf.len()`, payload length) input words into `buf` and returns how many.
pub fn read_input(buf: &mut [u32]) -> usize {
    let input = public_input();
    for (dst, src) in buf.iter_mut().zip(input) {
        // SAFETY: `src` is a reference, so valid for reads.
        *dst = unsafe { read_volatile(src) };
    }
    buf.len().min(input.len())
}

/// The words committed to the journal so far.
pub fn journal() -> &'static [u32] {
    // SAFETY: `commit` writes only past the words committed so far, and the header word, which is
    // outside the slice. So nothing writes a word of the slice once it's returned.
    unsafe { payload(&JOURNAL) }
}

/// Appends `words` to the journal and adds their byte length to its header. It exits with status
/// 70 rather than overflow the window.
pub fn commit(words: &[u32]) {
    let len = journal().len();
    if words.len() > capacity(&JOURNAL) - len {
        exit(70);
    }
    let header = JOURNAL.start as *mut u32;
    for (i, &word) in words.iter().enumerate() {
        // SAFETY: payload word len + i lies in the window, which is aligned and mapped, past every
        // word a `journal` slice covers.
        unsafe { write_volatile(header.add(1 + len + i), word) };
    }
    // SAFETY: the header is an aligned word of mapped memory, outside every `journal` slice.
    unsafe { write_volatile(header, 4 * (len + words.len()) as u32) };
}
