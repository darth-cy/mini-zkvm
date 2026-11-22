//! The ELF loader. `load` turns a guest executable into a `ProgramImage`, the memory the guest
//! starts from. It accepts only what the guest toolchain produces: a little-endian ELF32 RISC-V
//! executable without compressed instructions, whose loadable segments lie apart in RAM, exactly
//! one of them executable and holding the entry point.

use stark::hash::sha256;
use std::ops::Range;

/// A guest program as the VM's initial memory.
pub struct ProgramImage {
    /// The address of the first instruction.
    pub entry: u32,
    /// All of memory, word i holding bytes [4i, 4i + 4) little-endian: the loaded segments, and
    /// zeros elsewhere.
    pub words: Box<[u32; abi::WORDS]>,
    /// The executable segment's addresses.
    pub code: Range<u32>,
}

impl ProgramImage {
    /// SHA-256 of entry, code.start and code.end, then all 2¹⁴ words, each as a u32 little-endian.
    /// The message always has this one layout of 12 + 2¹⁶ bytes, so the encoding is injective:
    /// distinct images hash distinct messages.
    pub fn identity(&self) -> [u8; 32] {
        let header = [self.entry, self.code.start, self.code.end];
        let words = header.iter().chain(self.words.iter());
        sha256(&words.flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>())
    }
}

/// `e_type`: an executable file.
const ET_EXEC: u16 = 2;
/// `e_machine`: RISC-V.
const EM_RISCV: u16 = 243;
/// The `e_flags` bit of code with compressed instructions.
const EF_RISCV_RVC: u32 = 0x1;
/// `p_type`: a loadable segment.
const PT_LOAD: u32 = 1;
/// The `p_flags` bit of an executable segment.
const PF_X: u32 = 0x1;

/// Loads a guest executable, or says why it's rejected. It must be a little-endian ELF32 file of
/// version 1, an ET_EXEC for EM_RISCV without EF_RISCV_RVC, with 32-byte program headers inside
/// the file. Headers other than PT_LOAD are ignored. Each PT_LOAD has filesz ≤ memsz, its file
/// bytes inside the file and [vaddr, vaddr + memsz) inside RAM, and no two overlap. Exactly one is
/// executable; its range, the code, is word-aligned and holds the word-aligned entry.
pub fn load(bytes: &[u8]) -> Result<ProgramImage, &'static str> {
    // The ELF header: e_ident[16], e_type at 16, e_machine at 18, e_entry at 24, e_phoff at 28,
    // e_flags at 36, e_phentsize at 42 and e_phnum at 44.
    let eh = bytes.get(..52).ok_or("shorter than an ELF32 header")?;
    ensure(eh[..4] == *b"\x7fELF", "not an ELF file")?;
    ensure(eh[4] == 1, "not ELF32")?;
    ensure(eh[5] == 1, "not little-endian")?;
    ensure(eh[6] == 1, "not ELF version 1")?;
    ensure(u16_at(eh, 16) == ET_EXEC, "not an executable")?;
    ensure(u16_at(eh, 18) == EM_RISCV, "not RISC-V")?;
    ensure(u32_at(eh, 36) & EF_RISCV_RVC == 0, "has compressed code")?;
    ensure(u16_at(eh, 42) == 32, "program headers are not 32 bytes")?;
    // At most 32 · (2¹⁶ − 1) bytes, so the product doesn't overflow.
    let phs = slice(bytes, u32_at(eh, 28), 32 * u32::from(u16_at(eh, 44)))
        .ok_or("program headers outside the file")?;

    // Each PT_LOAD as (address range, file bytes, p_flags). A program header has p_type at 0,
    // p_offset at 4, p_vaddr at 8, p_filesz at 16, p_memsz at 20 and p_flags at 24.
    let mut segments: Vec<(Range<u32>, &[u8], u32)> = Vec::new();
    for ph in phs.chunks_exact(32).filter(|ph| u32_at(ph, 0) == PT_LOAD) {
        let (vaddr, filesz, memsz) = (u32_at(ph, 8), u32_at(ph, 16), u32_at(ph, 20));
        ensure(filesz <= memsz, "segment larger in the file than in memory")?;
        let data = slice(bytes, u32_at(ph, 4), filesz).ok_or("segment outside the file")?;
        let end = vaddr.checked_add(memsz).ok_or("segment outside RAM")?;
        let in_ram = abi::RAM.start <= vaddr && end <= abi::RAM.end;
        ensure(in_ram, "segment outside RAM")?;
        let apart = |(r, ..): &(Range<u32>, _, _)| r.end <= vaddr || end <= r.start;
        ensure(segments.iter().all(apart), "segments overlap")?;
        segments.push((vaddr..end, data, u32_at(ph, 24)));
    }
    let mut exec = segments.iter().filter(|(.., flags)| flags & PF_X != 0);
    let (Some((code, ..)), None) = (exec.next(), exec.next()) else {
        return Err("not exactly one executable segment");
    };
    let (code, entry) = (code.clone(), u32_at(eh, 24));
    let aligned = code.start % 4 == 0 && code.end % 4 == 0 && entry % 4 == 0;
    ensure(aligned, "code or entry not word-aligned")?;
    ensure(code.contains(&entry), "entry outside the code")?;

    let mut words = Box::new([0; abi::WORDS]);
    for (range, data, _) in &segments {
        for (addr, &byte) in (range.start..).zip(*data) {
            words[addr as usize / 4] |= u32::from(byte) << (8 * (addr % 4));
        }
    }
    Ok(ProgramImage { entry, words, code })
}

/// Ok if `ok`, else the reason `why`.
fn ensure(ok: bool, why: &'static str) -> Result<(), &'static str> {
    if ok { Ok(()) } else { Err(why) }
}

/// The `len` bytes at `offset`, if they lie inside `bytes`.
fn slice(bytes: &[u8], offset: u32, len: u32) -> Option<&[u8]> {
    bytes.get(offset as usize..offset.checked_add(len)? as usize)
}

/// The little-endian u16 at byte `at`.
fn u16_at(bytes: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([bytes[at], bytes[at + 1]])
}

/// The little-endian u32 at byte `at`.
fn u32_at(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}
