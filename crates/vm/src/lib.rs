//! The zkVM. `elf` loads a guest into a `ProgramImage`, `decode` decodes its code, `emu` runs it,
//! and `cpu` is the AIR that proves the run's cycles.
//!
//! `prove` is that pipeline: it loads an ELF, runs it on an input to its exit, builds the CPU
//! AIR's trace and proves it with the STARK. `verify` checks the proof against the ELF and the
//! public values alone, from which it rebuilds every public column of the AIR. The statement is
//! (program identity, input words, output words, exit code), and both start from `transcript`,
//! which absorbs all of it, with the trace height, before the first commitment.

pub mod cpu;
pub mod decode;
pub mod elf;
pub mod emu;

use cpu::CpuAir;
use elf::ProgramImage;
use stark::transcript::Transcript;
use stark::verifier::VerifyError::Malformed;
use std::ops::RangeInclusive;

/// The log₂ n that `verify` accepts, those of the traces a run can have: n is at least 2¹⁴, a row
/// per memory word, and at most 2²², as a run has under 2²² cycles.
const LOG_N: RangeInclusive<u32> = 14..=22;

/// A proof's public values: the statement but its program, which the verifier holds as the ELF.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Public {
    /// The input words.
    pub input: Vec<u32>,
    /// The output words, the run's journal.
    pub output: Vec<u32>,
    /// The exit status.
    pub exit_code: u32,
}

/// A proof: log₂ of its trace height n, and the STARK proof.
#[derive(Clone, Debug, PartialEq)]
pub struct Proof {
    /// log₂ n.
    pub log_n: u32,
    /// The STARK proof of the CPU AIR's trace.
    pub stark: stark::prover::Proof,
}

/// Why `prove` failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProveError {
    /// The ELF doesn't load, for this reason.
    Elf(&'static str),
    /// The run failed.
    Run(emu::Error),
    /// The STARK prover refused the trace, as when the run leaves the journal window other than
    /// as its byte length 4·len, its words, then zeros.
    Stark(stark::prover::ProveError),
}

/// Why `verify` rejected a proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// The ELF doesn't load, for this reason.
    Elf(&'static str),
    /// The STARK verifier's verdict: a malformed proof, a failed Merkle or FRI check, or a failed
    /// check at ζ. A log₂ n outside [14, 22], or an input or output too long for its window, is
    /// Malformed too.
    Stark(stark::verifier::VerifyError),
}

/// The transcript that `prove` and `verify` both start from. It absorbs the protocol's name, the
/// program's identity, log₂ n, the input words, the output words and the exit code, in that
/// order, each under its own label and every integer as a u32 little-endian. This happens before
/// any commitment, so no challenge exists until the whole statement is fixed. The verifier never
/// sees a commitment to the public columns: it evaluates them at ζ itself, where they enter only
/// linearly, so a statement left out would let a prover choose it after seeing ζ. It is `pub` so
/// that tests can play a cheating prover.
pub fn transcript(image: &ProgramImage, log_n: u32, public: &Public) -> Transcript {
    let bytes = |xs: &[u32]| xs.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>();
    let mut t = Transcript::new();
    t.absorb(b"protocol", b"mini-zkvm");
    t.absorb(b"program", &image.identity());
    t.absorb(b"log n", &log_n.to_le_bytes());
    t.absorb(b"input", &bytes(&public.input));
    t.absorb(b"output", &bytes(&public.output));
    t.absorb(b"exit code", &public.exit_code.to_le_bytes());
    t
}

/// Runs the ELF on `input` to its exit and proves the run. The public values are the input, the
/// journal and the exit code.
pub fn prove(elf: &[u8], input: &[u32]) -> Result<(Public, Proof), ProveError> {
    let image = elf::load(elf).map_err(ProveError::Elf)?;
    let execution = emu::run(&image, input).map_err(ProveError::Run)?;
    let public = Public {
        input: input.to_vec(),
        output: execution.journal().to_vec(),
        exit_code: execution.exit_code,
    };
    let air = CpuAir::new(&image, &public.input, &public.output, public.exit_code);
    let trace = air.trace(&execution);
    let log_n = trace.height().ilog2();
    let mut transcript = transcript(&image, log_n, &public);
    let stark = stark::prover::prove(&air, &trace, &mut transcript).map_err(ProveError::Stark)?;
    Ok((public, Proof { log_n, stark }))
}

/// Checks that `proof` proves the ELF's run to `public`. It never panics: it answers a log₂ n
/// outside [14, 22], or an input or output too long for its window, with Malformed, before
/// `CpuAir::new` or the STARK verifier sees it.
pub fn verify(elf: &[u8], public: &Public, proof: &Proof) -> Result<(), VerifyError> {
    let image = elf::load(elf).map_err(VerifyError::Elf)?;
    let shaped = LOG_N.contains(&proof.log_n)
        && public.input.len() <= abi::capacity(&abi::INPUT)
        && public.output.len() <= abi::capacity(&abi::JOURNAL);
    if !shaped {
        return Err(VerifyError::Stark(Malformed));
    }
    let air = CpuAir::new(&image, &public.input, &public.output, public.exit_code);
    let mut transcript = transcript(&image, proof.log_n, public);
    stark::verifier::verify(&air, 1 << proof.log_n, &proof.stark, &mut transcript)
        .map_err(VerifyError::Stark)
}
