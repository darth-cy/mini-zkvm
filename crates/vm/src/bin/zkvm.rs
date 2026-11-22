//! The zkVM's command line:
//!
//! ```text
//! zkvm run <elf> <words…>
//! zkvm prove <elf> <words…> -o <file>
//! zkvm verify <elf> <file>
//! ```
//!
//! The words are the input, as decimal u32s. `run` runs the guest and prints its output words, its
//! exit code and its cycle count. `prove` proves the run with `vm::prove`, prints the output words
//! and the exit code, and writes the proof file. `verify` checks a proof file with `vm::verify`,
//! then prints the statement it proves, the input words, output words and exit code, and OK. A
//! usage error prints the usage and exits with code 2. A failed run, proof or verification, or an
//! I/O error, prints one line and exits with code 1.
//!
//! A proof file is the public values, then the proof, with every integer a u32 little-endian:
//! - the input and the output, each as its count, then its words;
//! - the exit code, then log₂ n;
//! - the STARK proof, as `stark::prover::Proof::to_bytes` writes it.

use std::env;
use std::ffi::OsString;
use std::fmt::Debug;
use std::fs;
use std::process::ExitCode;
use vm::{Proof, ProveError, Public, VerifyError};

/// The usage, printed on a usage error.
const USAGE: &str = "usage: zkvm run <elf> <words…>
       zkvm prove <elf> <words…> -o <file>
       zkvm verify <elf> <file>
";

fn main() -> ExitCode {
    let args: Vec<OsString> = env::args_os().skip(1).collect();
    // A non-UTF-8 argument is a usage error.
    let args: Option<Vec<&str>> = args.iter().map(|arg| arg.to_str()).collect();
    // The command's result, or None on a usage error.
    let outcome = match args.as_deref() {
        Some(["run", elf, words @ ..]) => parse(words).map(|input| run(elf, &input)),
        Some(["prove", elf, words @ .., "-o", file]) => {
            parse(words).map(|input| prove(elf, &input, file))
        }
        Some(["verify", elf, file]) => Some(verify(elf, file)),
        _ => None,
    };
    match outcome {
        Some(Ok(())) => ExitCode::SUCCESS,
        Some(Err(message)) => {
            eprintln!("error: {message}");
            ExitCode::FAILURE
        }
        None => {
            eprint!("{USAGE}");
            ExitCode::from(2)
        }
    }
}

/// The input words, or None if one isn't a decimal u32.
fn parse(words: &[&str]) -> Option<Vec<u32>> {
    words.iter().map(|word| word.parse().ok()).collect()
}

/// Runs the guest and prints its output words, exit code and cycle count. Its errors print as
/// `vm::prove`'s do.
fn run(elf: &str, input: &[u32]) -> Result<(), String> {
    let image = vm::elf::load(&read(elf)?).map_err(|e| debug(ProveError::Elf(e)))?;
    let execution = vm::emu::run(&image, input).map_err(|e| debug(ProveError::Run(e)))?;
    show(execution.journal(), execution.exit_code);
    println!("cycles: {}", execution.cycles.len());
    Ok(())
}

/// Proves the run, prints its output words and exit code, and writes the proof file.
fn prove(elf: &str, input: &[u32], file: &str) -> Result<(), String> {
    let (public, proof) = vm::prove(&read(elf)?, input).map_err(debug)?;
    show(&public.output, public.exit_code);
    fs::write(file, encode(&public, &proof)).map_err(|e| format!("{file}: {e:?}"))
}

/// Checks the proof file against the guest, then prints the statement it proves and OK. The
/// statement comes from the file, so OK alone wouldn't say what was proven. A file that doesn't
/// parse is a malformed proof.
fn verify(elf: &str, file: &str) -> Result<(), String> {
    let (elf, bytes) = (read(elf)?, read(file)?);
    let malformed = VerifyError::Stark(stark::verifier::VerifyError::Malformed);
    let (public, proof) = decode(&bytes).ok_or_else(|| debug(malformed))?;
    vm::verify(&elf, &public, &proof).map_err(debug)?;
    print_words("input", &public.input);
    show(&public.output, public.exit_code);
    println!("OK");
    Ok(())
}

/// The bytes of the file at `path`.
fn read(path: &str) -> Result<Vec<u8>, String> {
    fs::read(path).map_err(|e| format!("{path}: {e:?}"))
}

/// An error's one-line message, its Debug form.
fn debug(error: impl Debug) -> String {
    format!("{error:?}")
}

/// Prints `name: w₀ w₁ …`.
fn print_words(name: &str, words: &[u32]) {
    let words: String = words.iter().map(|w| format!(" {w}")).collect();
    println!("{name}:{words}");
}

/// Prints the output words and the exit code.
fn show(output: &[u32], exit_code: u32) {
    print_words("output", output);
    println!("exit code: {exit_code}");
}

/// The proof file of `public` and `proof`, in the module doc's layout.
fn encode(public: &Public, proof: &Proof) -> Vec<u8> {
    let mut bytes = Vec::new();
    for words in [&public.input, &public.output] {
        // Each has at most 1023 words, as `vm::prove` succeeded.
        bytes.extend((words.len() as u32).to_le_bytes());
        bytes.extend(words.iter().flat_map(|w| w.to_le_bytes()));
    }
    bytes.extend(public.exit_code.to_le_bytes());
    bytes.extend(proof.log_n.to_le_bytes());
    bytes.extend(proof.stark.to_bytes());
    bytes
}

/// Parses a proof file, or returns None if it's truncated, has trailing bytes or holds a STARK
/// proof that doesn't parse.
fn decode(mut bytes: &[u8]) -> Option<(Public, Proof)> {
    let (input, output) = (words(&mut bytes)?, words(&mut bytes)?);
    let (exit_code, log_n) = (word(&mut bytes)?, word(&mut bytes)?);
    // `from_bytes` rejects trailing bytes, so the file ends with the proof.
    let stark = stark::prover::Proof::from_bytes(bytes)?;
    let public = Public {
        input,
        output,
        exit_code,
    };
    Some((public, Proof { log_n, stark }))
}

/// Takes a u32 off the front of `bytes`.
fn word(bytes: &mut &[u8]) -> Option<u32> {
    let (head, rest) = bytes.split_first_chunk()?;
    *bytes = rest;
    Some(u32::from_le_bytes(*head))
}

/// Takes a count, then that many words, off the front of `bytes`. A count larger than the bytes
/// left / 4 fails before anything is allocated.
fn words(bytes: &mut &[u8]) -> Option<Vec<u32>> {
    let count = word(bytes)? as usize;
    if count > bytes.len() / 4 {
        return None;
    }
    (0..count).map(|_| word(bytes)).collect()
}
