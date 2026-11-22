//! Univariate polynomials over BabyBear: the NTT, the coset low-degree extension (LDE), Horner
//! and Lagrange evaluation at Fp4 points, the AIR selectors, and the row-major trace `Matrix`.
//!
//! Conventions:
//! - H = ⟨ω_n⟩ for a power of two n, where ω_n = `Fp::two_adic_root(log₂ n)`. Trace row i is
//!   the point ω_n^i, and a bare ω means ω_n.
//! - A polynomial is its coefficient slice, lowest degree first.
//! - Every evaluation vector is in natural order, not bit-reversed.
//! - The LDE coset is g·⟨ω_{bn}⟩, with g = `Fp::GENERATOR` (31) and blowup b.

use field::{Fp, Fp4};

/// ω_n, the generator of H; n must be a power of two.
fn omega(n: usize) -> Fp {
    assert!(n.is_power_of_two());
    Fp::two_adic_root(n.trailing_zeros() as usize)
}

/// `a[i] ← Σ_j a[j]·w^{ij}` in place, for w of order n = a.len(), by radix-2 iterative
/// Cooley–Tukey: a bit-reversal permutation, then log₂ n butterfly stages.
fn transform(a: &mut [Fp], w: Fp) {
    let n = a.len();
    let log_n = n.trailing_zeros();
    // Starting at 1 skips the fixed point 0 and, for n = 1, a shift by usize::BITS that overflows.
    for i in 1..n {
        let j = i.reverse_bits() >> (usize::BITS - log_n);
        if i < j {
            a.swap(i, j);
        }
    }
    // Stage s joins adjacent transforms of size m/2 into ones of size m = 2^s; the twiddles are
    // the powers of w_m = w^(n/m), a primitive m-th root of unity.
    for s in 1..=log_n {
        let m = 1 << s;
        let w_m = w.pow((n / m) as u64);
        for block in a.chunks_mut(m) {
            let (lo, hi) = block.split_at_mut(m / 2);
            let mut t = Fp::ONE;
            for (x, y) in lo.iter_mut().zip(hi) {
                let (u, v) = (*x, *y * t);
                (*x, *y) = (u + v, u - v);
                t = t * w_m;
            }
        }
    }
}

/// Coefficients to values on H, in place: `a[i] ← Σ_j a[j]·ω_n^{ij}`, where n = a.len().
pub fn ntt(a: &mut [Fp]) {
    transform(a, omega(a.len()));
}

/// Values on H to coefficients, in place; the inverse of `ntt`.
pub fn intt(a: &mut [Fp]) {
    let n = a.len();
    transform(a, omega(n).inverse());
    let n_inv = Fp::from_u32(n as u32).inverse();
    for x in a {
        *x = *x * n_inv;
    }
}

/// `ntt` over Fp4. The twiddles lie in Fp, so the transform is Fp-linear and acts on each of
/// the four coordinates separately.
pub fn ntt_fp4(a: &mut [Fp4]) {
    per_coordinate(a, ntt);
}

/// `intt` over Fp4, which likewise acts on each of the four coordinates separately.
pub fn intt_fp4(a: &mut [Fp4]) {
    per_coordinate(a, intt);
}

/// Copies each coordinate of a into a vector, applies f to it, and writes it back.
fn per_coordinate(a: &mut [Fp4], f: fn(&mut [Fp])) {
    for k in 0..4 {
        let mut c: Vec<Fp> = a.iter().map(|x| x.0[k]).collect();
        f(&mut c);
        for (x, c_k) in a.iter_mut().zip(c) {
            x.0[k] = c_k;
        }
    }
}

/// The coset LDE of an n-row trace with blowup b, a power of two: each column's interpolant
/// evaluated on g·⟨ω_{bn}⟩, as a bn-row matrix of the same width. LDE row i is the point
/// g·ω_{bn}^i, and its next-row partner, that point times ω_n = ω_{bn}^b, is row (i + b) mod bn.
pub fn lde(trace: &Matrix, blowup: usize) -> Matrix {
    let (width, bn) = (trace.width(), blowup * trace.height());
    let mut values = vec![Fp::ZERO; bn * width];
    for c in 0..width {
        let mut col = trace.col(c);
        intt(&mut col);
        // Coefficient i times g^i turns f(X) into f(g·X).
        let mut g_i = Fp::ONE;
        for x in &mut col {
            *x = *x * g_i;
            g_i = g_i * Fp::GENERATOR;
        }
        col.resize(bn, Fp::ZERO);
        ntt(&mut col);
        for (r, v) in col.into_iter().enumerate() {
            values[r * width + c] = v;
        }
    }
    Matrix::new(width, values)
}

/// The polynomial `coeffs` at x ∈ Fp4, as c₀ + x·(c₁ + x·(c₂ + …)).
pub fn horner(coeffs: &[Fp], x: Fp4) -> Fp4 {
    coeffs.iter().rev().fold(Fp4::ZERO, |acc, &c| acc * x + c)
}

/// L_i(ζ) = ω^i·(ζ^n − 1)/(n·(ζ − ω^i)) for ζ off H, where L_i is the polynomial of degree < n
/// that is 1 at ω^i and 0 on the rest of H.
pub fn lagrange(n: usize, i: usize, zeta: Fp4) -> Fp4 {
    assert!(i < n);
    let w_i = omega(n).pow(i as u64);
    let z_h = zeta.pow(n as u128) - Fp::ONE;
    assert!(z_h != Fp4::ZERO);
    z_h * w_i * ((zeta - w_i) * Fp::from_u32(n as u32)).inverse()
}

/// Σ v·L_r(ζ) over the entries (r, v), for ζ off H: the interpolant, at ζ, of the column that
/// holds v at each row r and 0 elsewhere. Each entry costs O(log n) multiplications, and the
/// whole sum one Fp4 inversion.
pub fn eval_sparse(n: usize, entries: &[(usize, Fp)], zeta: Fp4) -> Fp4 {
    let w = omega(n);
    let z_h = zeta.pow(n as u128) - Fp::ONE;
    assert!(z_h != Fp4::ZERO);
    // Σ v·L_r(ζ) = Z_H(ζ)/n · Σ v·ω^r/(ζ − ω^r). The sum is kept as one fraction num/den, so it
    // costs a single inversion: Montgomery's batch-inversion trick specialised to a sum.
    let (mut num, mut den) = (Fp4::ZERO, Fp4::ONE);
    for &(r, v) in entries {
        assert!(r < n);
        let w_r = w.pow(r as u64);
        let d = zeta - w_r;
        num = num * d + den * (v * w_r);
        den = den * d;
    }
    z_h * num * (den * Fp::from_u32(n as u32)).inverse()
}

/// The AIR selectors at a point x off H: over Fp at the prover's LDE coset points, over Fp4 at
/// the verifier's ζ. Both impls name their constructor `at`, so call sites pick one with a
/// turbofish, as in `Selectors::<Fp>::at(n, x)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Selectors<F> {
    /// L_0(x): 1 on the first row of H, 0 on the rest.
    pub is_first: F,
    /// L_{n−1}(x): 1 on the last row of H, 0 on the rest.
    pub is_last: F,
    /// x − ω^{n−1}: zero on the last row of H and nowhere else on H.
    pub is_transition: F,
    /// Z_H(x) = x^n − 1: zero on all of H.
    pub z_h: F,
}

impl Selectors<Fp> {
    /// The selectors at x ∈ Fp off H, such as a point of the LDE coset.
    pub fn at(n: usize, x: Fp) -> Selectors<Fp> {
        let z_h = x.pow(n as u64) - Fp::ONE;
        assert!(z_h != Fp::ZERO);
        let w_last = omega(n).pow(n as u64 - 1);
        let n_fp = Fp::from_u32(n as u32);
        // `lagrange`'s formula, in Fp, for i = 0 and i = n − 1.
        Selectors {
            is_first: z_h * ((x - Fp::ONE) * n_fp).inverse(),
            is_last: z_h * w_last * ((x - w_last) * n_fp).inverse(),
            is_transition: x - w_last,
            z_h,
        }
    }
}

impl Selectors<Fp4> {
    /// The selectors at x ∈ Fp4 off H, such as the verifier's out-of-domain point ζ.
    pub fn at(n: usize, x: Fp4) -> Selectors<Fp4> {
        let z_h = x.pow(n as u128) - Fp::ONE;
        assert!(z_h != Fp4::ZERO);
        Selectors {
            is_first: lagrange(n, 0, x),
            is_last: lagrange(n, n - 1, x),
            is_transition: x - omega(n).pow(n as u64 - 1),
            z_h,
        }
    }
}

/// A row-major matrix over Fp, such as a trace or its LDE.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Matrix {
    width: usize,
    values: Vec<Fp>,
}

impl Matrix {
    /// The matrix whose rows are the consecutive `width`-element chunks of `values`.
    pub fn new(width: usize, values: Vec<Fp>) -> Matrix {
        assert!(width > 0 && values.len().is_multiple_of(width));
        Matrix { width, values }
    }

    /// The number of columns.
    pub fn width(&self) -> usize {
        self.width
    }

    /// The number of rows.
    pub fn height(&self) -> usize {
        self.values.len() / self.width
    }

    /// Row r.
    pub fn row(&self, r: usize) -> &[Fp] {
        &self.values[r * self.width..(r + 1) * self.width]
    }

    /// A copy of column c; panics if c ≥ width.
    pub fn col(&self, c: usize) -> Vec<Fp> {
        assert!(c < self.width); // row(r)[c] checks this too, but only if there is a row
        (0..self.height()).map(|r| self.row(r)[c]).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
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
        fn fp(&mut self) -> Fp {
            Fp::from_u32(self.u32())
        }
        fn fp4(&mut self) -> Fp4 {
            Fp4([self.fp(), self.fp(), self.fp(), self.fp()])
        }
    }

    #[test]
    fn intt_undoes_ntt() {
        let mut rng = Rng(1);
        for log_n in 0..=16 {
            let a: Vec<Fp> = (0..1 << log_n).map(|_| rng.fp()).collect();
            let mut b = a.clone();
            ntt(&mut b);
            intt(&mut b);
            assert_eq!(b, a);
            let a: Vec<Fp4> = (0..1 << log_n).map(|_| rng.fp4()).collect();
            let mut b = a.clone();
            ntt_fp4(&mut b);
            intt_fp4(&mut b);
            assert_eq!(b, a);
        }
    }

    #[test]
    fn ntt_matches_naive_evaluation() {
        let mut rng = Rng(2);
        let n = 1 << 8;
        let w = Fp::two_adic_root(8);
        let a: Vec<Fp> = (0..n).map(|_| rng.fp()).collect();
        let a4: Vec<Fp4> = (0..n).map(|_| rng.fp4()).collect();
        let (mut b, mut b4) = (a.clone(), a4.clone());
        ntt(&mut b);
        ntt_fp4(&mut b4);
        for i in 0..n {
            // Σ_j a_j·ω^{ij}
            let w_ij = |j: usize| w.pow((i * j) as u64);
            assert_eq!(b[i], (0..n).fold(Fp::ZERO, |s, j| s + a[j] * w_ij(j)));
            assert_eq!(b4[i], (0..n).fold(Fp4::ZERO, |s, j| s + a4[j] * w_ij(j)));
        }
    }

    #[test]
    fn lde_matches_horner_on_the_coset() {
        let mut rng = Rng(3);
        let n: usize = 32;
        let trace = Matrix::new(3, (0..3 * n).map(|_| rng.fp()).collect());
        let coeffs: Vec<Vec<Fp>> = (0..3)
            .map(|c| {
                let mut col = trace.col(c);
                intt(&mut col);
                col
            })
            .collect();
        let w_n = Fp::two_adic_root(n.ilog2() as usize);
        for b in [2, 4] {
            let ext = lde(&trace, b);
            assert_eq!((ext.height(), ext.width()), (b * n, 3));
            let w_bn = Fp::two_adic_root((b * n).ilog2() as usize);
            for i in 0..b * n {
                let x = Fp4::from(Fp::GENERATOR * w_bn.pow(i as u64));
                let next = ext.row((i + b) % (b * n));
                for ((&v, &v_next), f) in ext.row(i).iter().zip(next).zip(&coeffs) {
                    assert_eq!(Fp4::from(v), horner(f, x));
                    assert_eq!(Fp4::from(v_next), horner(f, x * w_n));
                }
            }
        }
    }

    #[test]
    fn eval_sparse_matches_dense_interpolation() {
        let mut rng = Rng(4);
        let n = 256;
        let entries = [0, 1, 100, n - 1].map(|r| (r, rng.fp()));
        let zeta = rng.fp4();
        let (mut col, mut sum) = (vec![Fp::ZERO; n], Fp4::ZERO);
        for &(r, v) in &entries {
            col[r] = v;
            sum = sum + lagrange(n, r, zeta) * v;
        }
        intt(&mut col);
        let dense = horner(&col, zeta);
        assert_eq!(eval_sparse(n, &entries, zeta), dense);
        assert_eq!(sum, dense);
    }

    #[test]
    fn selectors_match_their_interpolants() {
        // The closed forms are 0/0 on H, so compare them, off H, with the polynomials that
        // interpolate their expected values on H.
        let mut rng = Rng(5);
        let n = 64;
        let w = Fp::two_adic_root(6);
        let w_last = w.pow(n as u64 - 1);
        let mut first = vec![Fp::ZERO; n];
        first[0] = Fp::ONE;
        let mut last = vec![Fp::ZERO; n];
        last[n - 1] = Fp::ONE;
        let mut transition: Vec<Fp> = (0..n).map(|i| w.pow(i as u64) - w_last).collect();
        for col in [&mut first, &mut last, &mut transition] {
            intt(col);
        }
        let expected = |x: Fp4| Selectors {
            is_first: horner(&first, x),
            is_last: horner(&last, x),
            is_transition: horner(&transition, x),
            z_h: (0..n).fold(Fp4::ONE, |z, i| z * (x - w.pow(i as u64))), // Π_{h∈H}(x − h)
        };
        let zeta = rng.fp4();
        assert_eq!(Selectors::<Fp4>::at(n, zeta), expected(zeta));
        // Every point of the blowup-4 LDE coset g·⟨ω_{4n}⟩.
        let w_4n = Fp::two_adic_root(8);
        for i in 0..4 * n {
            let x = Fp::GENERATOR * w_4n.pow(i as u64);
            let s = Selectors::<Fp>::at(n, x);
            let lifted = Selectors {
                is_first: Fp4::from(s.is_first),
                is_last: Fp4::from(s.is_last),
                is_transition: Fp4::from(s.is_transition),
                z_h: Fp4::from(s.z_h),
            };
            assert_eq!(lifted, expected(Fp4::from(x)));
        }
    }

    #[test]
    #[ignore = "timing: cargo test -p poly --release -- --ignored --nocapture"]
    fn timing() {
        let mut rng = Rng(6);
        let mut a: Vec<Fp> = (0..1 << 20).map(|_| rng.fp()).collect();
        let start = Instant::now();
        ntt(&mut a);
        println!("ntt, 2^20 elements: {:?}", start.elapsed());

        let n = 1 << 14;
        let trace = Matrix::new(200, (0..200 * n).map(|_| rng.fp()).collect());
        let start = Instant::now();
        let ext = lde(&trace, 4);
        println!("lde, 200 × 2^14 trace, blowup 4: {:?}", start.elapsed());
        assert_eq!(ext.height(), 4 * n);
    }
}
