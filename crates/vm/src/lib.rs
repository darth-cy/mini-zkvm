//! The VM: `elf` loads a guest, `decode` turns its code into AIR operations, and `emu` runs it.

pub mod decode;
pub mod elf;
pub mod emu;
