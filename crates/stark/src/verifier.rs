//! The verifier. It replays the prover's transcript, checks the constraints at ζ against the
//! quotient, runs FRI on the DEEP function, and at each FRI query checks the three trees' rows and
//! the DEEP value they give. It takes every size from the AIR and n, never from the proof, and
//! answers a malformed proof with an error, never a panic.

use crate::air::{Air, aux_width, bus_constraints, combine, from_base};
use crate::fri;
use crate::merkle;
use crate::prover::{BLOWUP, Proof, RowOpening, deep};
use crate::transcript::Transcript;
use field::{Fp, Fp4};
use poly::{Selectors, eval_sparse};

/// Why `verify` rejected a proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// A length in the proof is not the one the AIR and n give.
    Malformed,
    /// FRI rejected, a trace row's Merkle path failed, or a query's DEEP value is not FRI's.
    Opening,
    /// The constraints at ζ do not match the quotient.
    Zeta,
}

/// Checks `proof` for `air` on n rows, a power of two ≥ 2. The caller must already have absorbed
/// the whole statement into `transcript`, as the prover's caller did; `verify` absorbs only the
/// proof.
pub fn verify<A: Air>(
    air: &A,
    n: usize,
    proof: &Proof,
    transcript: &mut Transcript,
) -> Result<(), VerifyError> {
    assert!(n.is_power_of_two() && n >= 2);
    let (w, a, size) = (air.width(), aux_width(air), BLOWUP * n);
    if proof.zeta.len() != w + a + 8 || proof.zeta_next.len() != w + a {
        return Err(VerifyError::Malformed);
    }

    let [main_root, aux_root, quotient_root] = &proof.roots;
    transcript.absorb_root(b"main", main_root);
    let gamma = transcript.challenge_fp4();
    let beta = transcript.challenge_fp4();
    transcript.absorb_root(b"aux", aux_root);
    let alpha = transcript.challenge_fp4();
    transcript.absorb_root(b"quotient", quotient_root);
    let zeta = transcript.challenge_fp4();
    transcript.absorb_fp4(b"zeta", &proof.zeta);
    transcript.absorb_fp4(b"zeta next", &proof.zeta_next);
    let lambda = transcript.challenge_fp4();

    // Σ_k α^k·C_k(ζ) = Z_H(ζ)·(Q₀(ζ) + ζ^n·Q₁(ζ)).
    let sel = Selectors::<Fp4>::at(n, zeta);
    let public: Vec<Fp4> = air
        .public_columns()
        .iter()
        .map(|column| eval_sparse(n, column, zeta))
        .collect();
    let (main, rest) = proof.zeta.split_at(w);
    let (aux, quotient) = rest.split_at(a);
    let (main_next, aux_next) = proof.zeta_next.split_at(w);
    let mut constraints = air.eval::<Fp4>(main, main_next, &public, &sel);
    constraints.extend(bus_constraints(
        &air.interactions::<Fp4>(main, &public),
        &from_base(aux),
        &from_base(aux_next),
        sel.is_first,
        gamma,
        beta,
    ));
    let q = from_base(quotient);
    if combine(&constraints, alpha) != sel.z_h * (q[0] + zeta.pow(n as u128) * q[1]) {
        return Err(VerifyError::Zeta);
    }

    let opened = fri::verify(n, &proof.fri, transcript).ok_or(VerifyError::Opening)?;
    let wrong_widths = |rows: &[RowOpening; 3]| rows.each_ref().map(|o| o.row.len()) != [w, a, 8];
    if proof.queries.len() != opened.len() || proof.queries.iter().any(wrong_widths) {
        return Err(VerifyError::Malformed);
    }
    let zeta_omega = zeta * Fp::two_adic_root(n.ilog2() as usize);
    let w_size = Fp::two_adic_root(size.ilog2() as usize);
    for (&(i, value), rows) in opened.iter().zip(&proof.queries) {
        for (root, opening) in proof.roots.iter().zip(rows) {
            if !merkle::verify(root, size, i, &opening.row, &opening.path) {
                return Err(VerifyError::Opening);
            }
        }
        let x = Fp::GENERATOR * w_size.pow(i as u64);
        let values = rows.each_ref().map(|opening| opening.row.as_slice());
        let openings = [(zeta, &proof.zeta[..]), (zeta_omega, &proof.zeta_next[..])];
        if deep(x, values, openings, lambda) != value {
            return Err(VerifyError::Opening);
        }
    }
    Ok(())
}
