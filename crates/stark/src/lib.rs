//! The STARK's commitment layer: SHA-256 (`hash`), Merkle trees over the rows of a matrix
//! (`merkle`), the Fiat–Shamir transcript (`transcript`), and the FRI low-degree test (`fri`).

pub mod fri;
pub mod hash;
pub mod merkle;
pub mod transcript;
