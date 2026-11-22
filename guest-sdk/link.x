/* The guest's layout in program RAM, [0x1000, 0xE000) in crates/abi. crt0's .text.init comes
   first, so the entry point `_start` is at 0x1000. The linker fails if a section doesn't fit. */
MEMORY
{
  RAM (rwx) : ORIGIN = 0x1000, LENGTH = 0xD000
}

ENTRY(_start)

SECTIONS
{
  .text : { KEEP(*(.text.init)) *(.text .text.*) } > RAM
  .rodata : { *(.rodata .rodata.* .srodata .srodata.*) } > RAM
  .data : { *(.data .data.* .sdata .sdata.*) } > RAM
  .bss : { *(.bss .bss.* .sbss .sbss.* COMMON) } > RAM
  /DISCARD/ : { *(.eh_frame .eh_frame_hdr) }
}
