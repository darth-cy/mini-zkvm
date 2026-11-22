//! Building the guests for the tests.

use std::env;
use std::fs::{self, File};
use std::path::Path;
use std::process::Command;

/// Builds the guests with `cargo build --release --locked` into `target_dir` and returns the ELFs
/// of fib and gcd. Panics with cargo's stderr if the build fails.
///
/// Cargo runs in `guests/` without the inherited `CARGO_*` variables and `RUSTFLAGS`: some, such as
/// `CARGO_ENCODED_RUSTFLAGS` and `CARGO_TARGET_DIR`, would override `guests/.cargo/config.toml` or
/// the target directory. Nothing is cached between calls: cargo's freshness check makes a repeat
/// build cheap, and its lock on the build directory serializes the builds of parallel tests. But a
/// build, even a fresh one, can replace the ELFs it copies to `riscv32i-unknown-none-elf/release`
/// (cargo does on macOS), and a test reading one then would find it missing. So a lock on a file in
/// `target_dir` keeps each build together with its reads.
pub fn build_guests(target_dir: &Path) -> [Vec<u8>; 2] {
    fs::create_dir_all(target_dir).unwrap();
    let lock = File::create(target_dir.join("build-guests.lock")).unwrap();
    lock.lock().unwrap();
    let mut cargo = Command::new(env!("CARGO"));
    cargo.current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../guests"));
    cargo.args(["build", "--release", "--locked", "--target-dir"]);
    cargo.arg(target_dir);
    for (key, _) in env::vars_os() {
        let name = key.to_str().unwrap_or("");
        if name.starts_with("CARGO_") || name == "RUSTFLAGS" {
            cargo.env_remove(&key);
        }
    }
    let out = cargo.output().expect("cargo runs");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "guest build failed:\n{stderr}");
    let release = target_dir.join("riscv32i-unknown-none-elf/release");
    ["fib", "gcd"].map(|guest| fs::read(release.join(guest)).unwrap())
}

/// The guests' ELFs, fib and gcd, built in their default target directory, `guests/target`.
pub fn guests() -> [Vec<u8>; 2] {
    build_guests(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../guests/target"))
}
