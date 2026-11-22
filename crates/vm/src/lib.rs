//! The VM: `elf` loads a guest, `decode` decodes it, `emu` runs it, and `cpu` proves its cycles.

pub mod cpu;
pub mod decode;
pub mod elf;
pub mod emu;
