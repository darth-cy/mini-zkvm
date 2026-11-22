//! The STARK's commitment layer: SHA-256 (`hash`), Merkle trees over the rows of a matrix
//! (`merkle`), and the Fiat–Shamir transcript (`transcript`).

pub mod hash;
pub mod merkle;
pub mod transcript;
