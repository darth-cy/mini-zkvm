//! The CPU AIR: one row per cycle, proving that each row executes the instruction it fetches, and
//! that the registers and RAM behave as memory.
//!
//! A run of T cycles, the last one the EXIT ecall, fills the active rows 0 to T − 1, and padding
//! fills the rest of the n = max(2¹⁴, the next power of two above T) rows. Row r also holds the
//! program table's entry for the code word at 4r: 8 public columns hold its fetched values, all 0
//! if the word is Invalid or outside the code. On the FETCH bus each active row consumes (pc, its
//! fetched values) once, and each row r supplies (4·clk, its public values) mult times. So every
//! active row runs the program's instruction at its pc, and as its op is ≥ 1, never a word
//! without a Valid instruction.
//!
//! Memory is one space of 2¹⁴ words, checked offline on the MEM bus. The registers x0–x31 are
//! words 0–31 and RAM, bytes [0x1000, 0x10000), is words 0x400 to 0x3fff: the program table keeps
//! rs1, rs2 and rd below 32, and the address pins keep LW's and SW's word, c / 4, in RAM. Cycle c
//! makes four accesses, at ts = 4c + s: s = 1 reads rs1 as a, s = 2 reads rs2 as v2, s = 3, on LW
//! and SW only, turns the RAM word m into ram_new, and s = 4 writes rd_val over rd_old. An access
//! to word w, last accessed at prev_ts, consumes (w, prev_ts, old) and produces (w, ts, new). Row i
//! is word i's boundary: it produces (i, 0, init_i) and consumes (i, fts_i, fin_i), and as clk
//! counts the rows, each word has exactly one of each.
//!
//! If every access has prev_ts < ts and the bus balances, every read returns the most recent
//! write. A word's produced tuples have distinct timestamps, so each is consumed exactly once.
//! Then, by induction over the word's accesses in ts order, the earliest can consume only the
//! initial tuple, the only older one, each later one only its predecessor's output, the only older
//! one left, and the final tuple consumes the last output. By the same induction every value is a
//! pair of 16-bit limbs: the initial ones are, and each write is of bits, a flag, pc + 4 or values
//! read.
//!
//! prev_ts < ts is an ordering lookup: each access splits its gap, ts − prev_ts − 1, as 4q + r with
//! r in two bit columns, and looks up q on the RANGE bus, where each row supplies its clk. So the
//! gap is in [0, 4n). ts and prev_ts, a produced timestamp, are at most 4n, so a negative gap is
//! at least p − 4n − 1 in the field, and as 8n < p, no q < n and r < 4 make it.
//!
//! Public columns hold the initial memory, the image with the input window filled, as limbs at
//! row = word, and the claimed journal window: jsel marks its rows, and on them the final values
//! must be out's, the header 4·len, the output words, then zeros. x0 carries only 0: its initial
//! value is 0, as `elf::load` places every segment in RAM, and the rd mask makes every write to it
//! 0.
//!
//! A word is either a run of 32 bit columns, whose booleanity is its range check, or a limb pair
//! (lo, hi) of 16 bits each. The constraints, in order:
//! 1. Row structure (0–6): clk counts the rows, and the active rows are a prefix that starts at
//!    the entry and ends at the one ECALL.
//! 2. Selectors (7–29): one per `Op`, exactly one set on an active row and none on padding, and
//!    op names it.
//! 3. Booleanity (30–159) of the bits of a, b, c and sh, and of the carries k0 and k1.
//! 4. Operands (160–163): b is imm or rs2's value, and sh is one-hot at b mod 32 on a shift.
//! 5. The adder (164–165), c = a + b, or a + !b + 1 = a − b for SUB, SLT, SLTU and the branches,
//!    with a carry out of each limb. Then the flags (166–169): ltu = 1 − k1, lt = ltu ⊕ a₃₁ ⊕ b₃₁,
//!    eq = [c = 0] and the branch's taken.
//! 6. Bitwise (170–201): AND, OR and XOR bit by bit, then the three shifts (202–233).
//! 7. rd's value (234–235), 0 for x0.
//! 8. Control flow (236–239): the next pc, and a word-aligned LW or SW address in
//!    [0x1000, 0x10000).
//! 9. ECALL (240–243): a7 = EXIT, and a0 is the exit code.
//! 10. Memory (244–255): the gaps' r bits are booleans, ram_new is m on LW and v2 on SW, and the
//!     journal window's final values are out's.

use crate::decode::{Instruction, Op, ProgramTable};
use crate::elf::ProgramImage;
use crate::emu::{Execution, initial_memory};
use abi::capacity;
use field::Fp;
use poly::{Matrix, Selectors};
use stark::air::{Air, Field};

/// The clock, r on row r.
pub const CLK: usize = 0;
/// 1 on a row that executes a cycle, 0 on padding.
pub const ACTIVE: usize = 1;
/// The program counter.
pub const PC: usize = 2;
/// The fetched operation, op + 1 for `Op` op, so that it's never an empty table row's 0.
pub const OP: usize = 3;
/// The fetched rs1.
pub const RS1: usize = 4;
/// The fetched rs2.
pub const RS2: usize = 5;
/// The fetched rd.
pub const RD: usize = 6;
/// Bits 0–15 of the fetched imm.
pub const IMM_LO: usize = 7;
/// Bits 16–31 of the fetched imm.
pub const IMM_HI: usize = 8;
/// The fetched b_imm: whether b is imm rather than rs2's value.
pub const B_IMM: usize = 9;
/// The fetched rd_zero: whether rd is x0.
pub const RD_ZERO: usize = 10;
/// The 21 selectors, one per `Op`, in `Op` order: op's is column SEL + op as usize.
pub const SEL: usize = 11;
/// The bits of a, rs1's value.
pub const A: usize = 32;
/// The bits of b, imm if b_imm, else rs2's value.
pub const B: usize = 64;
/// The bits of c, the ALU result.
pub const C: usize = 96;
/// The shift amount, one-hot in 32 columns.
pub const SH: usize = 128;
/// rs2's value, as a limb pair.
pub const V2: usize = 160;
/// The RAM word, LW's loaded word or SW's overwritten one, as a limb pair.
pub const M: usize = 162;
/// The value written to rd, as a limb pair.
pub const RD_VAL: usize = 164;
/// The adder's carry out of the low limb.
pub const K0: usize = 166;
/// The adder's carry out of the high limb.
pub const K1: usize = 167;
/// (1 − k1) ⊕ a₃₁ ⊕ b₃₁, which is a < b, signed, when the adder subtracts.
pub const LT: usize = 168;
/// Whether c is 0.
pub const EQ: usize = 169;
/// The inverse of c's popcount, or 0 if c is 0: eq's witness.
pub const EQ_INV: usize = 170;
/// Whether the branch is taken.
pub const TAKEN: usize = 171;
/// The inverse of c₁₂ + c₁₃ + c₁₄ + c₁₅ on LW and SW: the witness that the address is ≥ 0x1000.
pub const GUARD_INV: usize = 172;
/// How many times this row's program-table entry is fetched.
pub const MULT: usize = 173;
/// Each access's prev_ts, in slot order: rs1, rs2, RAM, rd.
pub const PREV_TS: usize = 174;
/// Each access's (ts − prev_ts − 1) mod 4 as two bits, low then high, in slot order.
pub const R: usize = 178;
/// The RAM word after the access, m on LW and v2 on SW, as a limb pair.
pub const RAM_NEW: usize = 186;
/// rd's value before the write, as a limb pair.
pub const RD_OLD: usize = 188;
/// Word clk's final value, as a limb pair.
pub const FIN: usize = 190;
/// The timestamp of word clk's last access, 0 if there is none.
pub const FTS: usize = 192;
/// How many ordering lookups name this row's clk.
pub const RANGE_MULT: usize = 193;
/// The number of columns.
pub const WIDTH: usize = 194;

/// The fetch bus's tag: (pc, the fetched values).
pub const FETCH: u32 = 1;
/// The memory bus's tag: (word, timestamp, value lo, value hi).
pub const MEM: u32 = 2;
/// The ordering lookups' tag: (q), supplied by each row as its clk.
pub const RANGE: u32 = 3;

/// Init lo and hi, the public columns after the program table's 8: the initial memory's limbs at
/// row = word.
const INIT: usize = 8;
/// jsel, the public column that is 1 on each row of the journal window.
const JSEL: usize = 10;
/// Out lo and hi, the public columns of the claimed journal window's limbs.
const OUT: usize = 11;
/// The number of public columns.
const PUBLIC: usize = 13;

/// The CPU AIR of one program, input, output and exit code.
pub struct CpuAir {
    table: ProgramTable,
    entry: u32,
    exit_code: u32,
    /// The initial memory's nonzero words, as (word, value).
    init: Vec<(usize, u32)>,
    output: Vec<u32>,
}

impl CpuAir {
    /// The AIR of the runs of `image` on `input` that exit with `exit_code` and leave `output` in
    /// the journal: the window ends holding its byte length, its words, then zeros. It panics with
    /// "input too long" or "output too long" if `input` or `output` is longer than its window's
    /// 1023 payload words.
    pub fn new(image: &ProgramImage, input: &[u32], output: &[u32], exit_code: u32) -> CpuAir {
        let init = initial_memory(image, input).expect("input too long");
        assert!(output.len() <= capacity(&abi::JOURNAL), "output too long");
        CpuAir {
            table: ProgramTable::new(image),
            entry: image.entry,
            exit_code,
            init: init
                .iter()
                .copied()
                .enumerate()
                .filter(|&(_, x)| x != 0)
                .collect(),
            output: output.to_vec(),
        }
    }

    /// The trace of `execution`, which must be a run of this program: it panics at a cycle whose
    /// pc isn't a Valid instruction's. Row r < T is cycle r, and the rest are padding. Row i is
    /// also word i's boundary, with its final value and timestamp, 0 if i ≥ 2¹⁴.
    pub fn trace(&self, execution: &Execution) -> Matrix {
        use Op::*;
        let cycles = &execution.cycles;
        let n = (cycles.len() + 1).next_power_of_two().max(1 << 14);
        // counts[r]: the number of cycles whose pc is 4r.
        let mut counts = vec![0; n];
        for cycle in cycles {
            counts[cycle.pc as usize / 4] += 1;
        }
        // ranges[q]: the number of accesses whose gap is 4q + r for an r < 4. Every q is < n,
        // because ts ≤ 4T and T < n.
        let mut ranges = vec![0; n];
        let (mut values, mut pc) = (Vec::with_capacity(n * WIDTH), 0);
        for (r, count) in counts.into_iter().enumerate() {
            // Every cell but the two inverses is a small integer, so the row starts as u32s.
            let mut row = [0; WIDTH];
            (row[CLK], row[MULT]) = (r as u32, count);
            if r < abi::WORDS {
                let fin = execution.fin[r];
                (row[FIN], row[FIN + 1], row[FTS]) = (fin & 0xFFFF, fin >> 16, execution.fts[r]);
            }
            // A padding row has no operation, and a, b, c and the carries are 0.
            let (mut op, mut a, mut b, mut c, mut k0, mut k1) = (None, 0, 0, 0, 0, 0);
            match cycles.get(r) {
                None => pc += 4,
                Some(cycle) => {
                    let k = (cycle.pc - self.table.code.start) as usize / 4;
                    let ins = self.table.rows[k].expect("a run fetches only Valid instructions");
                    let v2 = cycle.rs2.old;
                    (op, pc, a) = (Some(ins.op), cycle.pc, cycle.rs1.old);
                    b = if ins.b_imm { ins.imm } else { v2 };
                    (c, k0, k1) = alu(ins.op, a, b);
                    row[ACTIVE] = 1;
                    row[OP..=RD_ZERO].copy_from_slice(&fetched(&ins));
                    row[SEL + ins.op as usize] = 1;
                    if matches!(ins.op, Sll | Srl | Sra) {
                        row[SH + (b & 31) as usize] = 1;
                    }
                    // rd's value is the record's, not recomputed, so the pre-check checks the
                    // emulator.
                    let (m, ram_new) = cycle.ram.map_or((0, 0), |x| (x.old, x.new));
                    let pairs = [
                        (V2, v2),
                        (M, m),
                        (RD_VAL, cycle.rd.new),
                        (RAM_NEW, ram_new),
                        (RD_OLD, cycle.rd.old),
                    ];
                    for (at, x) in pairs {
                        (row[at], row[at + 1]) = (x & 0xFFFF, x >> 16);
                    }
                    // Access j is at ts = 4r + j + 1, and the emulator guarantees prev_ts < ts.
                    let accesses = [Some(cycle.rs1), Some(cycle.rs2), cycle.ram, Some(cycle.rd)];
                    for (j, access) in accesses.into_iter().enumerate() {
                        let Some(access) = access else { continue };
                        let gap = (4 * r + j + 1) as u32 - access.prev_ts - 1;
                        row[PREV_TS + j] = access.prev_ts;
                        (row[R + 2 * j], row[R + 2 * j + 1]) = (gap & 1, (gap >> 1) & 1);
                        ranges[gap as usize / 4] += 1;
                    }
                }
            }
            row[PC] = pc;
            for i in 0..32 {
                (row[A + i], row[B + i], row[C + i]) = ((a >> i) & 1, (b >> i) & 1, (c >> i) & 1);
            }
            let (ltu, eq) = (k1 == 0, c == 0);
            let lt = ltu ^ (a >> 31 == 1) ^ (b >> 31 == 1);
            let taken = match op {
                Some(Beq) => eq,
                Some(Bne) => !eq,
                Some(Blt) => lt,
                Some(Bge) => !lt,
                Some(Bltu) => ltu,
                Some(Bgeu) => !ltu,
                _ => false,
            };
            (row[K0], row[K1], row[LT]) = (k0, k1, u32::from(lt));
            (row[EQ], row[TAKEN]) = (u32::from(eq), u32::from(taken));
            // `Fp::inverse` maps 0 to 0, as eq_inv needs when c is 0.
            let mut row = row.map(Fp::from_u32);
            row[EQ_INV] = Fp::from_u32(c.count_ones()).inverse();
            if matches!(op, Some(Lw | Sw)) {
                row[GUARD_INV] = Fp::from_u32(((c >> 12) & 0xF).count_ones()).inverse();
            }
            values.extend(row);
        }
        for (q, count) in ranges.into_iter().enumerate() {
            values[q * WIDTH + RANGE_MULT] = Fp::from_u32(count);
        }
        Matrix::new(WIDTH, values)
    }
}

/// An instruction's fetched values, the columns OP to RD_ZERO.
fn fetched(ins: &Instruction) -> [u32; 8] {
    [
        ins.op as u32 + 1,
        ins.rs1,
        ins.rs2,
        ins.rd,
        ins.imm & 0xFFFF,
        ins.imm >> 16,
        u32::from(ins.b_imm),
        u32::from(ins.rd_zero()),
    ]
}

/// The c, k0 and k1 of a row of `op` on a and b.
fn alu(op: Op, a: u32, b: u32) -> (u32, u32, u32) {
    use Op::*;
    let s = b & 31;
    match op {
        Add | Jalr | Lw | Sw => add(a, b, 0),
        Sub | Slt | Sltu | Beq | Bne | Blt | Bge | Bltu | Bgeu => add(a, !b, 1),
        Xor => (a ^ b, 0, 0),
        Or => (a | b, 0, 0),
        And => (a & b, 0, 0),
        Sll => (a << s, 0, 0),
        Srl => (a >> s, 0, 0),
        Sra => (((a as i32) >> s) as u32, 0, 0),
        Jal | Ecall => (0, 0, 0),
    }
}

/// a + b + carry, limb by limb: the sum mod 2³², and the carries out of the low and high limbs.
fn add(a: u32, b: u32, carry: u32) -> (u32, u32, u32) {
    let k0 = ((a & 0xFFFF) + (b & 0xFFFF) + carry) >> 16;
    let k1 = ((a >> 16) + (b >> 16) + k0) >> 16;
    (a.wrapping_add(b).wrapping_add(carry), k0, k1)
}

/// Σ_i 2^i·bits_i, by Horner from the top bit.
fn binary<F: Field>(bits: &[F]) -> F {
    let (zero, two) = (F::from(Fp::ZERO), F::from(Fp::from_u32(2)));
    bits.iter().rev().fold(zero, |acc, &x| acc * two + x)
}

impl Air for CpuAir {
    fn width(&self) -> usize {
        WIDTH
    }

    /// Each Valid program-table row k puts its fetched values at row code.start / 4 + k, which is
    /// its pc / 4. Invalid rows put nothing, so they read as all-zero. Init and out put each
    /// nonzero word's limbs at row = word, and jsel is 1 on the journal window's rows.
    fn public_columns(&self) -> Vec<Vec<(usize, Fp)>> {
        let mut columns = vec![Vec::new(); PUBLIC];
        for (r, ins) in (self.table.code.start as usize / 4..).zip(&self.table.rows) {
            if let Some(ins) = ins {
                for (column, x) in columns.iter_mut().zip(fetched(ins)) {
                    column.push((r, Fp::from_u32(x)));
                }
            }
        }
        let journal = abi::JOURNAL.start as usize / 4..abi::JOURNAL.end as usize / 4;
        columns[JSEL] = journal.clone().map(|r| (r, Fp::ONE)).collect();
        // The claimed journal window: the header, the byte length 4·len, then the output.
        let window = [&[4 * self.output.len() as u32][..], &self.output[..]].concat();
        let out: Vec<(usize, u32)> = journal.zip(window).collect();
        for (at, words) in [(INIT, &self.init), (OUT, &out)] {
            for &(r, x) in words.iter().filter(|(_, x)| *x != 0) {
                columns[at].push((r, Fp::from_u32(x & 0xFFFF)));
                columns[at + 1].push((r, Fp::from_u32(x >> 16)));
            }
        }
        columns
    }

    fn eval<F: Field>(
        &self,
        local: &[F],
        next: &[F],
        public: &[F],
        selectors: &Selectors<F>,
    ) -> Vec<F> {
        use Op::*;
        let Selectors {
            is_first,
            is_last,
            is_transition,
            ..
        } = *selectors;
        let int = |x: u32| F::from(Fp::from_u32(x));
        let (zero, one, two) = (int(0), int(1), int(2));
        let sum = |xs: &[F]| xs.iter().fold(zero, |acc, &x| acc + x);
        // A bit run's limbs.
        let (lo, hi) = (|w: &[F]| binary(&w[..16]), |w: &[F]| binary(&w[16..]));
        let word = |at: usize| &local[at..at + 32];
        let (a, b, c, sh) = (word(A), word(B), word(C), word(SH));
        let sel = |op: Op| local[SEL + op as usize];
        let shift = sel(Sll) + sel(Srl) + sel(Sra);
        let branch = sel(Beq) + sel(Bne) + sel(Blt) + sel(Bge) + sel(Bltu) + sel(Bgeu);
        let sub = sel(Sub) + sel(Slt) + sel(Sltu) + branch;
        let adder = sub + sel(Add) + sel(Jalr) + sel(Lw) + sel(Sw);
        let alu_c = sel(Add) + sel(Sub) + shift + sel(Xor) + sel(Or) + sel(And);
        let (link, mem) = (sel(Jal) + sel(Jalr), sel(Lw) + sel(Sw));
        let (active, pc, fall) = (local[ACTIVE], local[PC], local[PC] + int(4));
        let (lt, ltu, eq, taken) = (local[LT], one - local[K1], local[EQ], local[TAKEN]);

        // Row structure.
        let mut constraints = vec![
            is_first * local[CLK],
            is_transition * (next[CLK] - local[CLK] - one),
            active * (active - one),
            is_first * (active - one),
            is_last * active,
            // An ecall is followed by padding, padding by padding, and any other active row by an
            // active row.
            is_transition * (next[ACTIVE] - active + sel(Ecall)),
            is_first * (pc - int(self.entry)),
        ];

        // Selectors: booleans that sum to active, and op is the set one's index + 1.
        let sels = &local[SEL..SEL + 21];
        constraints.extend(sels.iter().map(|&s| s * (s - one)));
        constraints.push(sum(sels) - active);
        let op = sels
            .iter()
            .zip(1..)
            .fold(zero, |acc, (&s, k)| acc + int(k) * s);
        constraints.push(local[OP] - op);

        // Booleanity: the bits are the range check on a, b and c.
        let bits = a.iter().chain(b).chain(c).chain(sh).chain(&local[K0..=K1]);
        constraints.extend(bits.map(|&x| x * (x - one)));

        // Operands: b is imm or rs2's value, and a shift's amount is b's low five bits.
        let b_imm = local[B_IMM];
        let amount = sh
            .iter()
            .zip(0..)
            .fold(zero, |acc, (&s, k)| acc + int(k) * s);
        constraints.extend([
            lo(b) - (b_imm * local[IMM_LO] + (one - b_imm) * local[V2]),
            hi(b) - (b_imm * local[IMM_HI] + (one - b_imm) * local[V2 + 1]),
            sum(sh) - shift,
            shift * (amount - binary(&b[..5])),
        ]);

        // The adder, on b's limb or, when it subtracts, its complement, and the flags.
        let limb = |b_l: F| b_l + sub * (int(0xFFFF) - two * b_l);
        // x = a₃₁ ⊕ b₃₁.
        let x = a[31] + b[31] - two * a[31] * b[31];
        let s = sum(c);
        constraints.extend([
            adder * (lo(a) + limb(lo(b)) + sub - lo(c) - int(1 << 16) * local[K0]),
            adder * (hi(a) + limb(hi(b)) + local[K0] - hi(c) - int(1 << 16) * local[K1]),
            // lt = ltu ⊕ a₃₁ ⊕ b₃₁, ungated, at degree 3.
            lt - (ltu + x - two * ltu * x),
            eq * s,
            eq + s * local[EQ_INV] - one,
            taken
                - (sel(Beq) * eq
                    + sel(Bne) * (one - eq)
                    + sel(Blt) * lt
                    + sel(Bge) * (one - lt)
                    + sel(Bltu) * ltu
                    + sel(Bgeu) * (one - ltu)),
        ]);

        // Bitwise: AND, OR and XOR bit by bit, then the shifts, SRA filling from a₃₁.
        let (and, or, xor) = (sel(And), sel(Or), sel(Xor));
        for i in 0..32 {
            let (a_i, b_i, ab) = (a[i], b[i], a[i] * b[i]);
            let (or_i, xor_i) = (a_i + b_i - ab, a_i + b_i - two * ab);
            constraints.push((and + or + xor) * c[i] - and * ab - or * or_i - xor * xor_i);
        }
        for i in 0..32 {
            let left = (0..=i).fold(zero, |acc, k| acc + sh[k] * a[i - k]);
            let right = (0..32 - i).fold(zero, |acc, k| acc + sh[k] * a[i + k]);
            constraints.push(
                shift * c[i]
                    - sel(Sll) * left
                    - (sel(Srl) + sel(Sra)) * right
                    - sel(Sra) * a[31] * sum(&sh[32 - i..]),
            );
        }

        // rd, where the (1 − rd_zero) mask keeps x0 zero.
        let mask = one - local[RD_ZERO];
        let rd_lo =
            alu_c * lo(c) + sel(Slt) * lt + sel(Sltu) * ltu + link * fall + sel(Lw) * local[M];
        constraints.extend([
            local[RD_VAL] - mask * rd_lo,
            local[RD_VAL + 1] - mask * (alu_c * hi(c) + sel(Lw) * local[M + 1]),
        ]);

        // Control flow. Branch and JAL targets are < 2¹⁶ and live in imm_lo, JALR goes to c with
        // bit 0 cleared, and padding keeps adding 4. LW and SW have c₁₆…c₃₁ = 0, c₀ = c₁ = 0 and
        // some bit of c₁₂…c₁₅ set, so their address is word-aligned in [0x1000, 0x10000), above
        // the registers.
        let jump = taken + sel(Jal);
        let target = jump * (local[IMM_LO] - fall) + sel(Jalr) * (lo(c) - c[0] - fall);
        constraints.extend([
            is_transition * (next[PC] - fall - target),
            (sel(Jalr) + mem) * hi(c),
            mem * (c[0] + c[1]),
            mem * (sum(&c[12..16]) * local[GUARD_INV] - one),
        ]);

        // ECALL: a7 = EXIT, which is < 2¹⁶, and a0 is the public exit code.
        let ecall = sel(Ecall);
        constraints.extend([
            ecall * (lo(a) - int(abi::EXIT)),
            ecall * hi(a),
            ecall * (local[V2] - int(self.exit_code & 0xFFFF)),
            ecall * (local[V2 + 1] - int(self.exit_code >> 16)),
        ]);

        // Memory: the gaps' r bits, ram_new, which is m on LW and v2 on SW, and the journal
        // window's final values, which are out's.
        constraints.extend(local[R..R + 8].iter().map(|&x| x * (x - one)));
        let jsel = public[JSEL];
        constraints.extend([
            mem * local[RAM_NEW] - sel(Lw) * local[M] - sel(Sw) * local[V2],
            mem * local[RAM_NEW + 1] - sel(Lw) * local[M + 1] - sel(Sw) * local[V2 + 1],
            jsel * (local[FIN] - public[OUT]),
            jsel * (local[FIN + 1] - public[OUT + 1]),
        ]);
        constraints
    }

    /// The fetch and the program table, then each access's consumption, production and ordering
    /// lookup, in slot order, then the range table and row clk's initial and final tuples.
    fn interactions<F: Field>(&self, local: &[F], public: &[F]) -> Vec<(F, Vec<F>)> {
        let int = |x: u32| F::from(Fp::from_u32(x));
        let (zero, one, clk, active) = (int(0), int(1), local[CLK], local[ACTIVE]);
        let fetch = int(FETCH);
        let fetched = [&[fetch, local[PC]][..], &local[OP..=RD_ZERO]].concat();
        let table = [&[fetch, int(4) * clk][..], &public[..INIT]].concat();
        let mut interactions = vec![(active, fetched), (zero - local[MULT], table)];

        // Each access's multiplicity, word, and old and new values. The RAM word, c₂…c₁₅, is the
        // byte address / 4.
        let pair = |at: usize| [local[at], local[at + 1]];
        let a = [binary(&local[A..A + 16]), binary(&local[A + 16..A + 32])];
        let mem = local[SEL + Op::Lw as usize] + local[SEL + Op::Sw as usize];
        let accesses = [
            (active, local[RS1], a, a),
            (active, local[RS2], pair(V2), pair(V2)),
            (mem, binary(&local[C + 2..C + 16]), pair(M), pair(RAM_NEW)),
            (active, local[RD], pair(RD_OLD), pair(RD_VAL)),
        ];
        let quarter = F::from(Fp::from_u32(4).inverse());
        for (j, (mu, w, old, new)) in accesses.into_iter().enumerate() {
            let (ts, prev_ts) = (int(4) * clk + int(j as u32 + 1), local[PREV_TS + j]);
            let r = local[R + 2 * j] + int(2) * local[R + 2 * j + 1];
            interactions.extend([
                (zero - mu, vec![int(MEM), w, prev_ts, old[0], old[1]]),
                (mu, vec![int(MEM), w, ts, new[0], new[1]]),
                (mu, vec![int(RANGE), (ts - prev_ts - one - r) * quarter]),
            ]);
        }

        let (init, fin) = (&public[INIT..INIT + 2], &local[FIN..FIN + 2]);
        interactions.extend([
            (zero - local[RANGE_MULT], vec![int(RANGE), clk]),
            (one, vec![int(MEM), clk, zero, init[0], init[1]]),
            (zero - one, vec![int(MEM), clk, local[FTS], fin[0], fin[1]]),
        ]);
        interactions
    }
}
