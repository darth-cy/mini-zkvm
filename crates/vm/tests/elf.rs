//! The guests build and load with the entry at 0x1000 and the code in RAM, their identities
//! survive a rebuild, and the loader rejects other files: the host binary, another machine and
//! truncations.

mod common;

use std::fs;
use std::path::Path;
use vm::elf;

/// The guests' ELFs, fib and gcd, built in their default target directory, `guests/target`.
fn guests() -> [Vec<u8>; 2] {
    common::build_guests(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../guests/target"))
}

#[test]
fn guests_load() {
    for bytes in guests() {
        let image = elf::load(&bytes).unwrap();
        assert_eq!(image.entry, 0x1000);
        assert!(abi::RAM.start <= image.code.start && image.code.end <= abi::RAM.end);
        assert!(image.code.contains(&image.entry));
    }
}

#[test]
fn identity_survives_a_rebuild() {
    let fresh = Path::new(env!("CARGO_TARGET_TMPDIR")).join("guests");
    if fresh.exists() {
        fs::remove_dir_all(&fresh).unwrap();
    }
    let rebuilt = common::build_guests(&fresh);
    let identities = |elfs: [Vec<u8>; 2]| elfs.map(|bytes| elf::load(&bytes).unwrap().identity());
    let ids = identities(guests());
    assert_eq!(ids, identities(rebuilt));
    assert_ne!(ids[0], ids[1]);
}

#[test]
fn rejects_the_host_binary() {
    // Mach-O on macOS, which fails the magic; ELF64 on Linux, which fails the class.
    let host = fs::read(std::env::current_exe().unwrap()).unwrap();
    assert!(elf::load(&host).is_err());
}

#[test]
fn rejects_another_machine() {
    let [mut fib, _] = guests();
    fib[18..20].copy_from_slice(&62u16.to_le_bytes()); // e_machine: x86-64
    assert_eq!(elf::load(&fib).err(), Some("not RISC-V"));
}

#[test]
fn rejects_truncations() {
    let [fib, _] = guests();
    let header_only = elf::load(&fib[..52]).err();
    assert_eq!(header_only, Some("program headers outside the file"));
    // Cut halfway through the executable segment, found from the program headers: e_phoff at
    // 28 and e_phnum at 44, then p_type at 0, p_offset at 4, p_filesz at 16 and p_flags at 24.
    let at = |i: usize| u32::from_le_bytes(fib[i..i + 4].try_into().unwrap()) as usize;
    let phnum = u16::from_le_bytes([fib[44], fib[45]]) as usize;
    let mut phs = (0..phnum).map(|k| at(28) + 32 * k);
    let ph = phs.find(|&ph| at(ph) == 1 && at(ph + 24) & 1 == 1).unwrap();
    let cut = elf::load(&fib[..at(ph + 4) + at(ph + 16) / 2]).err();
    assert_eq!(cut, Some("segment outside the file"));
}
