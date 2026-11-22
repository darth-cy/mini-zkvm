//! FRI, the low-degree test: a proof that f, an Fp4-valued function given by its N values on the
//! coset D = g·⟨ω_N⟩ (g = `Fp::GENERATOR`, value j is f(g·ω_N^j)), has degree < d, for N = 4d.
//! Blowup 4 (rate 1/4), 64 queries, folding by 2, no grinding.
//!
//! - Layers. Layer k holds f_k, with f_0 = f, at the N_k = N/2^k points x_j = g^{2^k}·ω_{N_k}^j.
//!   Its leaf j, for j < N_k/2, is the pair (f_k(x_j), f_k(−x_j)) = (layer[j], layer[j + N_k/2]),
//!   as a row of 8 base-field values: c₀ … c₃ of the first element, then of the second.
//! - Commit. While a layer has more than 4 points (log₂ d times), the prover commits its
//!   N_k/2 × 8 matrix, absorbs the root as "fri layer", draws β ∈ Fp4 and folds leaf j = (a, b)
//!   into point j of layer k + 1: f_{k+1}(x_j²) = (a + b)/2 + β·(a − b)/(2x_j). Each fold halves
//!   the degree, so for deg f < d the 4 values left are one constant c. The prover sends the
//!   first of them in the clear as c, absorbed as "fri final", and leaves the check to `verify`.
//! - Query. 64 indices i ∈ [0, N) are drawn. In layer k, i is at i_k = i mod N_k: in leaf
//!   i_k mod N_k/2, at position i_k / (N_k/2) of the pair. The prover opens that leaf in every
//!   layer. The verifier checks each path, checks that the value at i_k is the fold of layer
//!   k − 1's leaf, and that the fold of the last layer's leaf is c.
//!
//! The verifier takes every size from d, never from the proof, and returns `None`, rather than
//! panicking, for a proof of the wrong shape.

use crate::merkle;
use crate::transcript::Transcript;
use field::{Fp, Fp4, P};
use poly::{Matrix, omega};
use std::array;

/// N/d: f is committed at rate 1/4, and the last layer has 4 points. It is also the STARK's LDE
/// blowup, so that its DEEP function, of degree < n on 4n points, has this rate.
pub(crate) const BLOWUP: usize = 4;
/// The number of queries.
const QUERIES: usize = 64;
/// 2⁻¹ in Fp, since 2·(⌊p/2⌋ + 1) = p + 1.
const TWO_INV: Fp = Fp::from_u32(P / 2 + 1);

/// One leaf of one layer, with its Merkle path.
#[derive(Clone, Debug, PartialEq)]
pub struct Opening {
    /// (f_k(x), f_k(−x)).
    pub pair: [Fp4; 2],
    /// The sibling hashes from the leaf up to the layer's root.
    pub path: Vec<[u8; 32]>,
}

/// A FRI proof.
#[derive(Clone, Debug, PartialEq)]
pub struct Proof {
    /// The root of each layer, one per fold.
    pub roots: Vec<[u8; 32]>,
    /// The constant c that the last fold must produce.
    pub final_value: Fp4,
    /// `queries[q][k]` is query q's opening in layer k.
    pub queries: Vec<Vec<Opening>>,
}

/// Proves that f, given by `evals`, its values on D, has degree < d = N/4, where N =
/// `evals.len()` must be a power of two ≥ 8. Returns the proof and the query indices, in draw
/// order.
pub fn prove(evals: &[Fp4], transcript: &mut Transcript) -> (Proof, Vec<usize>) {
    let n = evals.len();
    assert!(n.is_power_of_two() && n >= 8);
    let (mut layer, mut roots, mut committed) = (evals.to_vec(), Vec::new(), Vec::new());
    for k in 0..(n / BLOWUP).ilog2() {
        let half = layer.len() / 2;
        let leaves: Vec<[Fp4; 2]> = (0..half).map(|j| [layer[j], layer[j + half]]).collect();
        let rows = leaves.iter().flat_map(|&pair| leaf_row(pair)).collect();
        let (root, tree) = merkle::commit(&Matrix::new(8, rows));
        transcript.absorb_root(b"fri layer", &root);
        let beta = transcript.challenge_fp4();
        // x_j = g^{2^k}·ω^j for ω = ω_{N_k}, so x_j⁻¹ = g^{−2^k}·(ω⁻¹)^j.
        let w_inv = omega(layer.len()).inverse();
        let mut x_inv = Fp::GENERATOR.pow(1 << k).inverse();
        layer = Vec::with_capacity(half);
        for &pair in &leaves {
            layer.push(fold(pair, beta, x_inv));
            x_inv = x_inv * w_inv;
        }
        roots.push(root);
        committed.push((tree, leaves));
    }
    let final_value = layer[0];
    transcript.absorb_fp4(b"fri final", &[final_value]);
    let indices: Vec<usize> = (0..QUERIES)
        .map(|_| transcript.challenge_index(n))
        .collect();
    let queries = indices
        .iter()
        .map(|&i| {
            committed
                .iter()
                .map(|(tree, leaves)| {
                    let leaf = i % leaves.len();
                    let (pair, (_, path)) = (leaves[leaf], tree.open(leaf));
                    Opening { pair, path }
                })
                .collect()
        })
        .collect();
    let proof = Proof {
        roots,
        final_value,
        queries,
    };
    (proof, indices)
}

/// Checks a proof that f has degree < d, for a power of two d ≥ 2. On success, returns the 64
/// query indices i, each with f(g·ω_N^i) as layer 0 opened it. FRI binds these values to the
/// layer-0 root but not to any definition of f, so the caller must check them against its own.
pub fn verify(d: usize, proof: &Proof, transcript: &mut Transcript) -> Option<Vec<(usize, Fp4)>> {
    assert!(d.is_power_of_two() && d >= 2);
    let (n, layers) = (BLOWUP * d, d.ilog2() as usize);
    // `merkle::verify` checks each path's length against the leaf count N_k/2.
    if proof.roots.len() != layers
        || proof.queries.len() != QUERIES
        || proof.queries.iter().any(|query| query.len() != layers)
    {
        return None;
    }
    let betas: Vec<Fp4> = (0..layers)
        .map(|k| {
            transcript.absorb_root(b"fri layer", &proof.roots[k]);
            transcript.challenge_fp4()
        })
        .collect();
    transcript.absorb_fp4(b"fri final", &[proof.final_value]);
    let mut opened = Vec::with_capacity(QUERIES);
    for q in 0..QUERIES {
        let (i, openings) = (transcript.challenge_index(n), &proof.queries[q]);
        // The value layer k must hold at i_k: the fold of layer k − 1, and for layer 0, f(x_i)
        // as opened, so that layer 0's check always passes.
        let f_i = openings[0].pair[i / (n / 2)];
        let mut value = f_i;
        for k in 0..layers {
            let Opening { pair, path } = &openings[k];
            let n_k = n >> k;
            let (i_k, half) = (i % n_k, n_k / 2);
            let (leaf, pos) = (i_k % half, i_k / half);
            let row = leaf_row(*pair);
            if !merkle::verify(&proof.roots[k], half, leaf, &row, path) || pair[pos] != value {
                return None;
            }
            let w = omega(n_k);
            let x = Fp::GENERATOR.pow(1 << k) * w.pow(leaf as u64);
            value = fold(*pair, betas[k], x.inverse());
        }
        if value != proof.final_value {
            return None;
        }
        opened.push((i, f_i));
    }
    Some(opened)
}

/// Folds the leaf (a, b) = (f_k(x), f_k(−x)) into f_{k+1}(x²) = (a + b)/2 + β·(a − b)/(2x). For
/// f_k(X) = e(X²) + X·o(X²), that is e(x²) + β·o(x²), so the degree halves.
fn fold([a, b]: [Fp4; 2], beta: Fp4, x_inv: Fp) -> Fp4 {
    (a + b + beta * (a - b) * x_inv) * TWO_INV
}

/// A leaf's Merkle row: the coefficients c₀ … c₃ of pair[0], then those of pair[1].
fn leaf_row(pair: [Fp4; 2]) -> [Fp; 8] {
    array::from_fn(|i| pair[i / 4].0[i % 4])
}

#[cfg(test)]
mod tests {
    use super::*;
    use poly::ntt_fp4;
    use std::time::Instant;

    // xorshift64
    struct Rng(u64);

    impl Rng {
        fn u32(&mut self) -> u32 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 as u32
        }
        fn fp4(&mut self) -> Fp4 {
            Fp4(array::from_fn(|_| Fp::from_u32(self.u32())))
        }
    }

    /// A random polynomial with `len` coefficients, on the n points of D: coefficient i times g^i
    /// gives f(g·X), whose size-n NTT is f at the points g·ω_n^j.
    fn random_poly(rng: &mut Rng, len: usize, n: usize) -> Vec<Fp4> {
        let mut evals: Vec<Fp4> = (0..len)
            .map(|i| rng.fp4() * Fp::GENERATOR.pow(i as u64))
            .collect();
        evals.resize(n, Fp4::ZERO);
        ntt_fp4(&mut evals);
        evals
    }

    /// The proof size in bytes: 32 per root and per path hash, and 16 per Fp4.
    fn size(proof: &Proof) -> usize {
        let openings = proof.queries.iter().flatten();
        let opened: usize = openings.map(|o| 2 * 16 + 32 * o.path.len()).sum();
        32 * proof.roots.len() + 16 + opened
    }

    #[test]
    fn honest_proofs_verify() {
        let mut rng = Rng(1);
        for d in [1 << 10, 1 << 14] {
            let evals = random_poly(&mut rng, d, BLOWUP * d);
            let (proof, indices) = prove(&evals, &mut Transcript::new());
            let opened = verify(d, &proof, &mut Transcript::new()).unwrap();
            assert_eq!(opened.len(), QUERIES);
            assert!(opened.iter().all(|&(i, v)| v == evals[i]));
            assert_eq!(opened.iter().map(|&(i, _)| i).collect::<Vec<_>>(), indices);
        }
    }

    #[test]
    fn wrong_degrees_fail() {
        let (mut rng, d) = (Rng(2), 1 << 10);
        let n = BLOWUP * d;
        let degree_d = random_poly(&mut rng, d + 1, n);
        let random = (0..n).map(|_| rng.fp4()).collect();
        for evals in [degree_d, random] {
            let proof = prove(&evals, &mut Transcript::new()).0;
            assert_eq!(verify(d, &proof, &mut Transcript::new()), None);
        }
    }

    #[test]
    fn a_prover_that_does_not_fold_fails() {
        // Layer 0 is an honest f and every later layer the zero function, so the final constant
        // is 0 and every path verifies: only the check that each layer holds the fold of the one
        // before can reject it.
        let d = 1 << 5;
        let n = BLOWUP * d;
        let f = random_poly(&mut Rng(3), d, n);
        let (mut t, mut layers) = (Transcript::new(), Vec::new());
        for k in 0..d.ilog2() {
            let half = n >> (k + 1);
            let leaves: Vec<[Fp4; 2]> = match k {
                0 => (0..half).map(|j| [f[j], f[j + half]]).collect(),
                _ => vec![[Fp4::ZERO; 2]; half],
            };
            let rows = leaves.iter().flat_map(|&pair| leaf_row(pair)).collect();
            let (root, tree) = merkle::commit(&Matrix::new(8, rows));
            t.absorb_root(b"fri layer", &root);
            t.challenge_fp4(); // β, which this prover ignores
            layers.push((root, tree, leaves));
        }
        t.absorb_fp4(b"fri final", &[Fp4::ZERO]);
        let queries = (0..QUERIES)
            .map(|_| {
                let i = t.challenge_index(n);
                layers
                    .iter()
                    .map(|(_, tree, leaves)| {
                        let leaf = i % leaves.len();
                        let (pair, (_, path)) = (leaves[leaf], tree.open(leaf));
                        Opening { pair, path }
                    })
                    .collect()
            })
            .collect();
        let roots = layers.iter().map(|(root, _, _)| *root).collect();
        let proof = Proof {
            roots,
            final_value: Fp4::ZERO,
            queries,
        };
        assert_eq!(verify(d, &proof, &mut Transcript::new()), None);
    }

    #[test]
    fn corrupted_proofs_fail() {
        let (mut rng, d) = (Rng(4), 1 << 5);
        let evals = random_poly(&mut rng, d, BLOWUP * d);
        let proof = prove(&evals, &mut Transcript::new()).0;
        assert!(verify(d, &proof, &mut Transcript::new()).is_some());
        let rejected = |bad: Proof| {
            assert_ne!(bad, proof);
            verify(d, &bad, &mut Transcript::new()).is_none()
        };
        for (q, openings) in proof.queries.iter().enumerate() {
            for (k, opening) in openings.iter().enumerate() {
                for h in [0, 1] {
                    let mut bad = proof.clone();
                    bad.queries[q][k].pair[h] = opening.pair[h] + Fp::ONE; // c₀ + 1
                    assert!(rejected(bad));
                }
                for e in 0..opening.path.len() {
                    let mut bad = proof.clone();
                    bad.queries[q][k].path[e][rng.u32() as usize % 32] ^= 1;
                    assert!(rejected(bad));
                }
            }
        }
        for k in 0..proof.roots.len() {
            let mut bad = proof.clone();
            bad.roots[k][rng.u32() as usize % 32] ^= 1;
            assert!(rejected(bad));
        }
        let mut bad = proof.clone();
        bad.final_value = bad.final_value + Fp::ONE;
        assert!(rejected(bad));
        // Wrong shapes give None, not a panic. Each drops a last element, so everything before it
        // stays honest: without its shape check, `verify` would index past the end of the roots,
        // of the queries or of query 0.
        let mut bad = proof.clone();
        bad.roots.pop();
        assert!(rejected(bad));
        let mut bad = proof.clone();
        bad.queries.pop();
        assert!(rejected(bad));
        let mut bad = proof.clone();
        bad.queries[0].pop();
        assert!(rejected(bad));
    }

    #[test]
    #[ignore = "timing: cargo test -p stark --release -- --ignored --nocapture"]
    fn timing() {
        let mut rng = Rng(5);
        for d in [1 << 10, 1 << 14] {
            let evals = random_poly(&mut rng, d, BLOWUP * d);
            let start = Instant::now();
            let proof = prove(&evals, &mut Transcript::new()).0;
            let proved = start.elapsed();
            let start = Instant::now();
            assert!(verify(d, &proof, &mut Transcript::new()).is_some());
            let verified = start.elapsed();
            let (log_d, bytes) = (d.ilog2(), size(&proof));
            println!("d = 2^{log_d}: prove {proved:?}, verify {verified:?}, {bytes} bytes");
        }
    }
}
