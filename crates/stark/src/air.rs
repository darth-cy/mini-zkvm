//! An AIR, and the LogUp bus its interactions feed, as the prover and the verifier share them.
//!
//! An AIR constrains an n-row trace, n a power of two and row r the point ω^r of H. It has
//! `width` main columns and some public columns, which the prover LDEs like main columns and the
//! verifier evaluates at ζ itself. Its `eval` constraints must vanish on all of H, and its
//! `interactions` put (multiplicity, tuple) pairs on one bus, which must balance: over the whole
//! trace, the multiplicities of each tuple sum to zero.
//!
//! The bus is LogUp. After the main commitment, γ, β ∈ Fp4 are drawn, and a pair (m, t) stands
//! for the fraction m/d(t), with the fingerprint d(t) = γ − Σ_j β^j·t_j. The aux trace proves
//! that the fractions of all rows sum to zero:
//! - With I interactions per row, interactions 2k and 2k + 1 pair into helper h_k, for
//!   k < K = ⌈I/2⌉. The constraint h·d₁·d₂ − (m₁·d₂ + m₂·d₁) makes h_k their sum, or h·d − m
//!   for a lone last interaction.
//! - The running sum Z has the constraints Z_next − Z − Σ_k h_k, on every row with no gating, and
//!   is_first·Z. Summed over all n rows, wrap included, the transitions give Σ_r Σ_k h_k(r) = 0.
//!
//! The aux columns are [h_0, …, h_{K−1}, Z], each an Fp4 column stored as its 4 base columns
//! c₀ … c₃, so the aux width is A = 4(K + 1); an AIR with no interactions still has Z, which is
//! then identically 0. The full constraint list is the `eval` constraints, the K helper
//! constraints, Z's transition, then is_first·Z, and the quotient combines it as Σ_k α^k·C_k.

use field::{Fp, Fp4};
use poly::Selectors;
use std::ops::{Add, Mul, Sub};

/// The field an AIR is evaluated over: `Fp` at the prover's coset points, `Fp4` at the
/// verifier's ζ. It has no methods; an AIR gets its constants through `From<Fp>`.
pub trait Field:
    Copy + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> + From<Fp>
{
}

impl Field for Fp {}
impl Field for Fp4 {}

/// An AIR. Its public scalars live in the implementing struct.
pub trait Air {
    /// The number of main columns.
    fn width(&self) -> usize;

    /// The public columns, each a sparse list of (row, value) entries; entries on the same row
    /// add.
    fn public_columns(&self) -> Vec<Vec<(usize, Fp)>>;

    /// The constraints at one point, from the main columns at the local and next rows, the public
    /// columns at the local row (they are never read at the next row) and the selectors. Each has
    /// degree ≤ 3, counting is_first and is_last as 1, and none uses `sel.z_h`.
    fn eval<F: Field>(&self, local: &[F], next: &[F], public: &[F], sel: &Selectors<F>) -> Vec<F>;

    /// The (multiplicity, tuple) pairs a row puts on the bus: the same number on every row, each
    /// linear in `local` and `public`. `tuple[0]` is a constant bus tag, and tuples that share a
    /// tag have the same length.
    fn interactions<F: Field>(&self, local: &[F], public: &[F]) -> Vec<(F, Vec<F>)>;
}

/// The basis element X of Fp4 = Fp[X]/(X⁴ − 11).
const X: Fp4 = Fp4([Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO]);

/// The aux width A = 4(K + 1). Every row has the same number I of interactions, so it is
/// counted at a zero row.
pub(crate) fn aux_width<A: Air>(air: &A) -> usize {
    let zeros = |len| vec![Fp::ZERO; len];
    let public = zeros(air.public_columns().len());
    let interactions = air.interactions::<Fp>(&zeros(air.width()), &public).len();
    4 * (interactions.div_ceil(2) + 1)
}

/// The fingerprint d(t) = γ − Σ_j β^j·t_j, by Horner in β.
fn fingerprint(tuple: &[Fp4], gamma: Fp4, beta: Fp4) -> Fp4 {
    gamma - tuple.iter().rev().fold(Fp4::ZERO, |acc, &t| acc * beta + t)
}

/// Each helper as a fraction (num, den): (m₁·d₂ + m₂·d₁, d₁·d₂) for interactions 2k and 2k + 1,
/// and (m, d) for a lone last one.
pub(crate) fn fractions(
    interactions: &[(Fp4, Vec<Fp4>)],
    gamma: Fp4,
    beta: Fp4,
) -> Vec<(Fp4, Fp4)> {
    interactions
        .chunks(2)
        .map(|chunk| {
            // num/den + m/d = (num·d + m·den)/(den·d), from 0/1.
            chunk
                .iter()
                .fold((Fp4::ZERO, Fp4::ONE), |(num, den), (m, t)| {
                    let d = fingerprint(t, gamma, beta);
                    (num * d + *m * den, den * d)
                })
        })
        .collect()
}

/// The bus constraints at one point, from its interactions, lifted to Fp4, and the aux values
/// [h_0, …, h_{K−1}, Z] there and at the next row: h_k·den_k − num_k for each helper, then
/// Z_next − Z − Σ_k h_k, then is_first·Z.
pub(crate) fn bus_constraints(
    interactions: &[(Fp4, Vec<Fp4>)],
    aux: &[Fp4],
    aux_next: &[Fp4],
    is_first: Fp4,
    gamma: Fp4,
    beta: Fp4,
) -> Vec<Fp4> {
    let k = aux.len() - 1;
    let (h, z, z_next) = (&aux[..k], aux[k], aux_next[k]);
    let helpers = fractions(interactions, gamma, beta);
    // The AIR puts as many interactions on the bus at every point.
    assert_eq!(helpers.len(), k);
    let mut constraints: Vec<Fp4> = h
        .iter()
        .zip(helpers)
        .map(|(&h, (num, den))| h * den - num)
        .collect();
    constraints.push(z_next - z - h.iter().fold(Fp4::ZERO, |sum, &h| sum + h));
    constraints.push(is_first * z);
    constraints
}

/// Σ_k α^k·C_k, by Horner in α.
pub(crate) fn combine(constraints: &[Fp4], alpha: Fp4) -> Fp4 {
    constraints
        .iter()
        .rev()
        .fold(Fp4::ZERO, |acc, &c| acc * alpha + c)
}

/// Fp4 columns' values from their base columns' values v₀ … v₃, four per column: Σ_c X^c·v_c, by
/// Horner in X. At ζ each v_c is itself in Fp4, so this is not placing v_c at coordinate c; at a
/// coset point, where v_c ∈ Fp, it is.
pub(crate) fn from_base(values: &[Fp4]) -> Vec<Fp4> {
    values
        .chunks(4)
        .map(|v| v.iter().rev().fold(Fp4::ZERO, |acc, &v_c| acc * X + v_c))
        .collect()
}
