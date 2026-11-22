//! The decoder. It canonicalizes RV32I minus sub-word memory (ADD SUB SLL SLT SLTU XOR SRL SRA OR
//! AND and their immediate forms, LUI AUIPC JAL JALR, the six branches, LW SW ECALL: 32
//! instructions) into 21 AIR operations, and everything else is Invalid.
//!
//! The canonical forms, in which b_imm means the second ALU operand is imm rather than rs2's
//! value, a register not named is x0 and an imm not named is 0:
//!
//! - OP: (rs1, rs2, rd).
//! - OP-IMM: ADDI is Add, SLTI Slt, and so on, as (rs1, rd, imm) with b_imm. imm is the
//!   sign-extended I-immediate, or just the shift amount for SLLI, SRLI and SRAI.
//! - LUI and AUIPC: Add, as (rd, imm) with b_imm. imm is the U-immediate, plus pc for AUIPC: a
//!   constant, because code is static.
//! - JAL: (rd, imm), and the branches: (rs1, rs2, imm), where imm is the absolute target.
//! - JALR and LW: (rs1, rd, imm) with b_imm, where imm is the sign-extended I-immediate.
//! - SW: (rs1, rs2, imm) with b_imm: the base, the stored register and the sign-extended
//!   S-immediate.
//! - ECALL: rs1 a7 and rs2 a0.
//!
//! Decoding is strict. A branch or JAL is Invalid if its target isn't the address of a code word:
//! outside the code, or not a multiple of 4, since code words are 4-aligned and there's no RVC.
//! OP needs funct7 0, or 0x20 for SUB and SRA, so the M extension is Invalid. SLLI needs funct7 0,
//! SRLI 0 and SRAI 0x20. JALR needs funct3 0, LOAD and STORE accept only LW and SW, and BRANCH's
//! funct3 2 and 3 are Invalid. ECALL is only the exact word 0x0000_0073, so EBREAK, the CSR
//! instructions and every other SYSTEM word are Invalid, as are FENCE and every other opcode.

use crate::elf::ProgramImage;
use std::ops::Range;

/// An AIR operation: the ten ALU operations Add to And, the six branches, Jal, Jalr, Lw, Sw and
/// Ecall.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Add,
    Sub,
    Sll,
    Slt,
    Sltu,
    Xor,
    Srl,
    Sra,
    Or,
    And,
    Beq,
    Bne,
    Blt,
    Bge,
    Bltu,
    Bgeu,
    Jal,
    Jalr,
    Lw,
    Sw,
    Ecall,
}

/// An instruction in canonical form.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Instruction {
    /// The operation.
    pub op: Op,
    /// The first source register.
    pub rs1: u32,
    /// The second source register.
    pub rs2: u32,
    /// The destination register.
    pub rd: u32,
    /// The immediate, the absolute target for a branch or JAL.
    pub imm: u32,
    /// Whether the second ALU operand is imm rather than rs2's value.
    pub b_imm: bool,
}

impl Instruction {
    /// Whether rd is x0: the AIR's rd_zero flag, a method so that it can't disagree with rd.
    pub fn rd_zero(&self) -> bool {
        self.rd == 0
    }
}

/// A program's code, decoded.
pub struct ProgramTable {
    /// The code's addresses.
    pub code: Range<u32>,
    /// One row per code word: row k decodes the word at code.start + 4k, and None is Invalid.
    pub rows: Vec<Option<Instruction>>,
}

impl ProgramTable {
    /// Decodes each word of the image's code, which is word-aligned, as `elf::load` ensures.
    pub fn new(image: &ProgramImage) -> ProgramTable {
        let rows = (image.code.clone().step_by(4))
            .map(|pc| decode(image.words[pc as usize / 4], pc, &image.code))
            .collect();
        ProgramTable {
            code: image.code.clone(),
            rows,
        }
    }
}

/// Decodes `word`, the instruction at `pc` in `code`, or returns None if it's Invalid.
fn decode(word: u32, pc: u32, code: &Range<u32>) -> Option<Instruction> {
    use Op::*;
    let (rd, funct3, rs1, rs2, funct7) = (
        (word >> 7) & 31,
        (word >> 12) & 7,
        (word >> 15) & 31,
        (word >> 20) & 31,
        word >> 25,
    );
    // The immediates, sign-extended from word[31]. I is word[31:20], and S is I with its low five
    // bits in rd's place. The branch and JAL offsets B and J are even and scatter their bits:
    // B[12|10:5] = word[31:25], B[4:1|11] = word[11:7] and J[20|10:1|11|19:12] = word[31:12].
    let sign = ((word as i32) >> 31) as u32;
    let i_imm = ((word as i32) >> 20) as u32;
    let s_imm = (i_imm & !31) | rd;
    let u_imm = word & 0xffff_f000;
    let b_off = (sign << 12) | ((word & 0x80) << 4) | ((word >> 20) & 0x7e0) | ((word >> 7) & 0x1e);
    let j_off = (sign << 20) | (word & 0xf_f000) | ((word >> 9) & 0x800) | ((word >> 20) & 0x7fe);
    // A branch or JAL target, which must be the address of a code word.
    let target = |off: u32| Some(pc.wrapping_add(off)).filter(|t| code.contains(t) && t % 4 == 0);
    // OP's operation: funct3 picks it, and funct7 must be 0, or 0x20 for SUB and SRA.
    let alu = |funct7| match funct7 {
        0 => Some([Add, Sll, Slt, Sltu, Xor, Srl, Or, And][funct3 as usize]),
        0x20 if funct3 == 0 => Some(Sub),
        0x20 if funct3 == 5 => Some(Sra),
        _ => None,
    };
    let branch = match funct3 {
        0 => Some(Beq),
        1 => Some(Bne),
        4 => Some(Blt),
        5 => Some(Bge),
        6 => Some(Bltu),
        7 => Some(Bgeu),
        _ => None,
    };
    let (op, rs1, rs2, rd, imm, b_imm) = match word & 0x7f {
        0x33 => (alu(funct7)?, rs1, rs2, rd, 0, false),
        // OP-IMM. A shift's imm is its shift amount, in rs2's place, and its funct7 is checked as
        // OP's is. The other operations' funct7 is part of imm.
        0x13 if funct3 == 1 || funct3 == 5 => (alu(funct7)?, rs1, 0, rd, rs2, true),
        0x13 => (alu(0)?, rs1, 0, rd, i_imm, true),
        0x37 => (Add, 0, 0, rd, u_imm, true),
        0x17 => (Add, 0, 0, rd, pc.wrapping_add(u_imm), true),
        0x6f => (Jal, 0, 0, rd, target(j_off)?, false),
        0x67 if funct3 == 0 => (Jalr, rs1, 0, rd, i_imm, true),
        0x63 => (branch?, rs1, rs2, 0, target(b_off)?, false),
        0x03 if funct3 == 2 => (Lw, rs1, 0, rd, i_imm, true),
        0x23 if funct3 == 2 => (Sw, rs1, rs2, 0, s_imm, true),
        0x73 if word == 0x73 => (Ecall, 17, 10, 0, 0, false),
        _ => return None,
    };
    Some(Instruction {
        op,
        rs1,
        rs2,
        rd,
        imm,
        b_imm,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use Op::*;

    #[test]
    fn canonical_forms() {
        let code = 0x1000..0x1100;
        let ins = |op, rs1, rs2, rd, imm, b_imm| {
            Some(Instruction {
                op,
                rs1,
                rs2,
                rd,
                imm,
                b_imm,
            })
        };
        // (word, pc, its decoding), the words checked against LLVM's assembler.
        let cases = [
            (0x0000_e137, 0x1000, ins(Add, 0, 0, 2, 0xe000, true)), // lui sp, 0xe
            (0x0000_1517, 0x1004, ins(Add, 0, 0, 10, 0x2004, true)), // auipc a0, 0x1
            (0xfff5_0513, 0x1000, ins(Add, 10, 0, 10, -1i32 as u32, true)), // addi a0, a0, -1
            (0x40d7_5793, 0x1000, ins(Sra, 14, 0, 15, 13, true)),   // srai a5, a4, 13
            (0x40c5_0533, 0x1000, ins(Sub, 10, 12, 10, 0, false)),  // sub a0, a0, a2
            (0x0100_80e7, 0x1000, ins(Jalr, 1, 0, 1, 0x10, true)),  // jalr ra, 0x10(ra)
            (0xffc5_a503, 0x1000, ins(Lw, 11, 0, 10, -4i32 as u32, true)), // lw a0, -4(a1)
            (0xfeb1_2c23, 0x1000, ins(Sw, 2, 11, 0, -8i32 as u32, true)), // sw a1, -8(sp)
            (0xfec5_9ce3, 0x1038, ins(Bne, 11, 12, 0, 0x1030, false)), // bne a1, a2, back 8
            (0x0080_006f, 0x1060, ins(Jal, 0, 0, 0, 0x1068, false)), // jal zero, +8
            (0x0000_0073, 0x1000, ins(Ecall, 17, 10, 0, 0, false)), // ecall
            (0x02a5_0533, 0x1000, None),                            // mul a0, a0, a0
            (0x0005_8503, 0x1000, None),                            // lb a0, 0(a1)
            (0x00b5_0023, 0x1000, None),                            // sb a1, 0(a0)
            (0x0ff0_000f, 0x1000, None),                            // fence
            (0xc000_1073, 0x1000, None),                            // csrrw zero, cycle, zero
            (0x0010_0073, 0x1000, None),                            // ebreak
            (0x1000_0063, 0x1000, None), // beq zero, zero, +0x100: the target is code.end
            (0x0000_0163, 0x1000, None), // beq zero, zero, +2: a misaligned target
            (0xffdf_f06f, 0x1000, None), // jal zero, -4: a target below the code
        ];
        for (word, pc, expected) in cases {
            assert_eq!(decode(word, pc, &code), expected, "{word:#010x} at {pc:#x}");
        }
    }
}
