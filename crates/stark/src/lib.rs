//! The STARK: SHA-256 (`hash`), Merkle trees over the rows of a matrix (`merkle`), the
//! Fiat–Shamir transcript (`transcript`), the FRI low-degree test (`fri`), and a univariate STARK
//! for one AIR (`air`, `prover`, `verifier`).

pub mod air;
pub mod fri;
pub mod hash;
pub mod merkle;
pub mod prover;
pub mod transcript;
pub mod verifier;
