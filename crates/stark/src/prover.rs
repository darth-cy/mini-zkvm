//! The prover, for an n-row trace at blowup 4. The LDE coset is D = g·⟨ω_{4n}⟩, g =
//! `Fp::GENERATOR`, whose point i is x_i = g·ω_{4n}^i. The caller seeds the transcript with the
//! statement; then:
//! 1. Commit the main trace's LDE, absorbed as "main". Draw γ, then β.
//! 2. Build the aux trace on H (see `air`), and commit its LDE, as "aux". Draw α.
//! 3. Evaluate Q = Σ_k α^k·C_k/Z_H on D and interpolate it. Its degree is < 2n, so Q = Q₀ + X^n·Q₁
//!    for chunks of degree < n. Commit the LDE of their 8 base columns, as "quotient". Draw ζ.
//! 4. Send every committed column at ζ (`zeta`: main, aux, quotient) and the main and aux columns
//!    at ζω (`zeta_next`), absorbed as "zeta" and "zeta next". Draw λ.
//! 5. Run FRI on the DEEP function (`deep`), of degree < n, and open the three trees at each FRI
//!    query.
//!
//! `Proof::to_bytes` writes integers as u32 little-endian, an Fp as its canonical value, an Fp4 as
//! its 4 coefficients, a hash as its 32 bytes, and a `Vec` as its u32 length, then its elements.
//! The fields go in struct order, the FRI proof's in its own.

use crate::air::{Air, aux_width, bus_constraints, combine, fractions, from_base};
use crate::fri;
use crate::merkle;
use crate::transcript::Transcript;
use field::{Fp, Fp4, P};
use poly::{Matrix, Selectors, horner, intt, intt_fp4, lde, ntt_fp4};
use std::collections::BTreeMap;
use std::iter;

/// The LDE blowup, which FRI's rate 1/4 matches.
pub(crate) const BLOWUP: usize = 4;

/// Why `prove` refused a trace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProveError {
    /// `eval` constraint `constraint` is nonzero at row `row`: the first such, in row order.
    Constraint { row: usize, constraint: usize },
    /// The multiplicities of `tuple` have a nonzero sum: the least such tuple, comparing canonical
    /// values lexicographically.
    Bus { tuple: Vec<Fp> },
    /// The quotient has degree ≥ 2n, as when a constraint has degree > 3.
    Degree,
}

/// A row of a committed LDE, with its Merkle path.
#[derive(Clone, Debug, PartialEq)]
pub struct RowOpening {
    /// The row.
    pub row: Vec<Fp>,
    /// The sibling hashes from its leaf up to the root.
    pub path: Vec<[u8; 32]>,
}

/// A proof.
#[derive(Clone, Debug, PartialEq)]
pub struct Proof {
    /// The roots of the main, aux and quotient LDEs.
    pub roots: [[u8; 32]; 3],
    /// Every committed column at ζ: main, aux, then quotient, w + A + 8 values.
    pub zeta: Vec<Fp4>,
    /// The main and aux columns at ζω, w + A values.
    pub zeta_next: Vec<Fp4>,
    /// FRI on the DEEP function.
    pub fri: fri::Proof,
    /// For each FRI query, in draw order, the main, aux and quotient rows at its index.
    pub queries: Vec<[RowOpening; 3]>,
}

/// Proves that `trace` satisfies `air`, after checking that it does: every `eval` constraint on
/// every row, then the bus, exactly, as a multiset. The trace must have `air.width()` columns and
/// n rows, a power of two ≥ 2, and the caller must already have absorbed the statement into
/// `transcript`.
pub fn prove<A: Air>(
    air: &A,
    trace: &Matrix,
    transcript: &mut Transcript,
) -> Result<Proof, ProveError> {
    check(air, trace)?;
    match run(air, trace, transcript) {
        (proof, true) => Ok(proof),
        (_, false) => Err(ProveError::Degree),
    }
}

/// `prove` without the pre-check, and ignoring the quotient's degree: it runs the protocol on any
/// trace of the right shape, satisfying or not, and never panics on a bad one. It is `pub` only
/// because cargo features are banned and later crates' tamper tests need it.
pub fn prove_unchecked<A: Air>(air: &A, trace: &Matrix, transcript: &mut Transcript) -> Proof {
    run(air, trace, transcript).0
}

/// n, after asserting that the trace has `air.width()` columns and n rows, a power of two ≥ 2.
fn height<A: Air>(air: &A, trace: &Matrix) -> usize {
    let n = trace.height();
    assert!(trace.width() == air.width() && n.is_power_of_two() && n >= 2);
    n
}

/// The public columns on H, or `None` if there are none, since a `Matrix` needs a column.
fn public_trace<A: Air>(air: &A, n: usize) -> Option<Matrix> {
    let columns = air.public_columns();
    let width = columns.len();
    let mut values = vec![Fp::ZERO; n * width];
    for (c, column) in columns.iter().enumerate() {
        for &(r, v) in column {
            values[r * width + c] = values[r * width + c] + v;
        }
    }
    (width > 0).then(|| Matrix::new(width, values))
}

/// Row r of the public columns, empty if there are none.
fn public_row(public: Option<&Matrix>, r: usize) -> &[Fp] {
    match public {
        Some(m) => m.row(r),
        None => &[],
    }
}

fn lift(xs: &[Fp]) -> Vec<Fp4> {
    xs.iter().map(|&x| Fp4::from(x)).collect()
}

/// `interactions::<Fp>`, lifted to Fp4.
fn lifted_interactions<A: Air>(air: &A, local: &[Fp], public: &[Fp]) -> Vec<(Fp4, Vec<Fp4>)> {
    let pairs = air.interactions::<Fp>(local, public);
    pairs.iter().map(|(m, t)| ((*m).into(), lift(t))).collect()
}

/// The pre-check: every `eval` constraint on every row of H, then the bus as a multiset.
fn check<A: Air>(air: &A, trace: &Matrix) -> Result<(), ProveError> {
    let n = height(air, trace);
    let public = public_trace(air, n);
    let omega = Fp::two_adic_root(n.ilog2() as usize);
    let w_last = omega.pow(n as u64 - 1);
    // The selectors' closed forms are 0/0 on H, so their values there are set directly.
    let mut w_r = Fp::ONE;
    for r in 0..n {
        let sel = Selectors {
            is_first: Fp::from_u32(u32::from(r == 0)),
            is_last: Fp::from_u32(u32::from(r == n - 1)),
            is_transition: w_r - w_last,
            z_h: Fp::ZERO,
        };
        let (local, next) = (trace.row(r), trace.row((r + 1) % n));
        let constraints = air.eval::<Fp>(local, next, public_row(public.as_ref(), r), &sel);
        if let Some(constraint) = constraints.iter().position(|&c| c != Fp::ZERO) {
            return Err(ProveError::Constraint { row: r, constraint });
        }
        w_r = w_r * omega;
    }
    // Each tuple's summed multiplicity, keyed by its canonical values.
    let mut sums: BTreeMap<Vec<u32>, Fp> = BTreeMap::new();
    for r in 0..n {
        for (m, tuple) in air.interactions::<Fp>(trace.row(r), public_row(public.as_ref(), r)) {
            let key = tuple.iter().map(|x| x.to_u32()).collect();
            let sum = sums.entry(key).or_insert(Fp::ZERO);
            *sum = *sum + m;
        }
    }
    match sums.into_iter().find(|&(_, sum)| sum != Fp::ZERO) {
        Some((tuple, _)) => Err(ProveError::Bus {
            tuple: tuple.into_iter().map(Fp::from_u32).collect(),
        }),
        None => Ok(()),
    }
}

/// The protocol, and whether the quotient has degree < 2n.
fn run<A: Air>(air: &A, trace: &Matrix, transcript: &mut Transcript) -> (Proof, bool) {
    let n = height(air, trace);
    let (w, a, size) = (air.width(), aux_width(air), BLOWUP * n);
    let public = public_trace(air, n);

    // 1. The main trace.
    let main = lde(trace, BLOWUP);
    let (main_root, main_tree) = merkle::commit(&main);
    transcript.absorb_root(b"main", &main_root);
    let gamma = transcript.challenge_fp4();
    let beta = transcript.challenge_fp4();

    // 2. The aux trace on H, h_k = num/den by one inversion per helper per row, and Z, with
    // Z(0) = 0 and Z(r + 1) = Z(r) + Σ_k h_k(r).
    let (mut values, mut z) = (Vec::with_capacity(n * a), Fp4::ZERO);
    for r in 0..n {
        let interactions = lifted_interactions(air, trace.row(r), public_row(public.as_ref(), r));
        let h: Vec<Fp4> = fractions(&interactions, gamma, beta)
            .into_iter()
            .map(|(num, den)| num * den.inverse())
            .collect();
        values.extend(h.iter().chain([&z]).flat_map(|v| v.0));
        z = h.iter().fold(z, |z, &h_k| z + h_k);
    }
    let aux_trace = Matrix::new(a, values);
    let aux = lde(&aux_trace, BLOWUP);
    let (aux_root, aux_tree) = merkle::commit(&aux);
    transcript.absorb_root(b"aux", &aux_root);
    let alpha = transcript.challenge_fp4();

    // 3. The quotient on D, where LDE row i's next row is row (i + 4) mod 4n.
    let w_size = Fp::two_adic_root(size.ilog2() as usize);
    let coset: Vec<Fp> = iter::successors(Some(Fp::GENERATOR), |&x| Some(x * w_size))
        .take(size)
        .collect();
    let public_lde = public.as_ref().map(|m| lde(m, BLOWUP));
    let aux_at = |i: usize| from_base(&lift(aux.row(i)));
    let mut q: Vec<Fp4> = (0..size)
        .map(|i| {
            let (local, next) = (main.row(i), main.row((i + BLOWUP) % size));
            let public_i = public_row(public_lde.as_ref(), i);
            let sel = Selectors::<Fp>::at(n, coset[i]);
            let mut constraints = lift(&air.eval::<Fp>(local, next, public_i, &sel));
            constraints.extend(bus_constraints(
                &lifted_interactions(air, local, public_i),
                &aux_at(i),
                &aux_at((i + BLOWUP) % size),
                sel.is_first.into(),
                gamma,
                beta,
            ));
            combine(&constraints, alpha) * sel.z_h.inverse()
        })
        .collect();
    // The values of Q(g·X) on ⟨ω_{4n}⟩ give its coefficients g^j·q_j.
    intt_fp4(&mut q);
    let g_inv = Fp::GENERATOR.inverse();
    let mut g_inv_j = Fp::ONE;
    for c in &mut q {
        *c = *c * g_inv_j;
        g_inv_j = g_inv_j * g_inv;
    }
    let low_degree = q[2 * n..].iter().all(|&c| c == Fp4::ZERO);
    let chunks = [&q[..n], &q[n..2 * n]];
    // Q₀ and Q₁ on H, as the columns [Q₀ c₀…c₃, Q₁ c₀…c₃].
    let mut on_h = chunks.map(|chunk| chunk.to_vec());
    on_h.iter_mut().for_each(|chunk| ntt_fp4(chunk));
    let rows = (0..n).flat_map(|r| on_h.iter().flat_map(move |chunk| chunk[r].0));
    let quotient = lde(&Matrix::new(8, rows.collect()), BLOWUP);
    let (quotient_root, quotient_tree) = merkle::commit(&quotient);
    transcript.absorb_root(b"quotient", &quotient_root);
    let zeta = transcript.challenge_fp4();

    // 4. Every committed base column is a polynomial with Fp coefficients.
    let mut polys: Vec<Vec<Fp>> = Vec::with_capacity(w + a + 8);
    for m in [trace, &aux_trace] {
        for c in 0..m.width() {
            let mut col = m.col(c);
            intt(&mut col);
            polys.push(col);
        }
    }
    for chunk in chunks {
        polys.extend((0..4).map(|c| chunk.iter().map(|x| x.0[c]).collect()));
    }
    let zeta_omega = zeta * Fp::two_adic_root(n.ilog2() as usize);
    let at_zeta: Vec<Fp4> = polys.iter().map(|p| horner(p, zeta)).collect();
    let at_zeta_omega: Vec<Fp4> = polys[..w + a]
        .iter()
        .map(|p| horner(p, zeta_omega))
        .collect();
    transcript.absorb_fp4(b"zeta", &at_zeta);
    transcript.absorb_fp4(b"zeta next", &at_zeta_omega);
    let lambda = transcript.challenge_fp4();

    // 5. DEEP, FRI, and the openings at FRI's queries.
    let f: Vec<Fp4> = coset
        .iter()
        .enumerate()
        .map(|(i, &x)| {
            let rows = [main.row(i), aux.row(i), quotient.row(i)];
            let openings = [(zeta, &at_zeta[..]), (zeta_omega, &at_zeta_omega[..])];
            deep(x, rows, openings, lambda)
        })
        .collect();
    let (fri, indices) = fri::prove(&f, transcript);
    let trees = [&main_tree, &aux_tree, &quotient_tree];
    let queries = indices
        .iter()
        .map(|&i| {
            trees.map(|tree| {
                let (row, path) = tree.open(i);
                RowOpening { row, path }
            })
        })
        .collect();
    let proof = Proof {
        roots: [main_root, aux_root, quotient_root],
        zeta: at_zeta,
        zeta_next: at_zeta_omega,
        fri,
        queries,
    };
    (proof, low_degree)
}

/// The DEEP function f(x) = Σ_k λ^k·(p_k(x) − v_k)/(x − z_k) at a point x of D, from the main, aux
/// and quotient LDE rows at x. Each opening (z, values) holds the values at z of the leading
/// columns of main ‖ aux ‖ quotient, and k runs over the openings in order: `zeta` at ζ, then
/// `zeta_next` at ζω. The prover evaluates f on D, and the verifier at each query, both here.
pub(crate) fn deep(x: Fp, rows: [&[Fp]; 3], openings: [(Fp4, &[Fp4]); 2], lambda: Fp4) -> Fp4 {
    let (mut f, mut lambda_k) = (Fp4::ZERO, Fp4::ONE);
    for (z, values) in openings {
        // Σ λ^k·(p_k(x) − v_k) over this opening, then one division by x − z.
        let mut sum = Fp4::ZERO;
        for (&p, &v) in rows.into_iter().flatten().zip(values) {
            sum = sum + lambda_k * (Fp4::from(p) - v);
            lambda_k = lambda_k * lambda;
        }
        f = f + sum * (Fp4::from(x) - z).inverse();
    }
    f
}

impl Proof {
    /// The proof's bytes, in the layout of the module doc.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        self.roots.iter().for_each(|root| put_hash(&mut out, root));
        put_vec(&mut out, &self.zeta, put_fp4);
        put_vec(&mut out, &self.zeta_next, put_fp4);
        put_vec(&mut out, &self.fri.roots, put_hash);
        put_fp4(&mut out, &self.fri.final_value);
        put_vec(&mut out, &self.fri.queries, |out, query| {
            put_vec(out, query, |out, opening| {
                opening.pair.iter().for_each(|x| put_fp4(out, x));
                put_vec(out, &opening.path, put_hash);
            });
        });
        put_vec(&mut out, &self.queries, |out, rows| {
            for opening in rows {
                put_vec(out, &opening.row, put_fp);
                put_vec(out, &opening.path, put_hash);
            }
        });
        out
    }

    /// Parses the layout of `to_bytes`. Returns `None` on truncation, on trailing bytes, and on
    /// an Fp ≥ p.
    pub fn from_bytes(bytes: &[u8]) -> Option<Proof> {
        let mut r = Reader(bytes);
        let proof = Proof {
            roots: [r.hash()?, r.hash()?, r.hash()?],
            zeta: r.vec(Reader::fp4)?,
            zeta_next: r.vec(Reader::fp4)?,
            fri: fri::Proof {
                roots: r.vec(Reader::hash)?,
                final_value: r.fp4()?,
                queries: r.vec(|r| {
                    r.vec(|r| {
                        let pair = [r.fp4()?, r.fp4()?];
                        Some(fri::Opening {
                            pair,
                            path: r.vec(Reader::hash)?,
                        })
                    })
                })?,
            },
            queries: r.vec(|r| Some([r.row()?, r.row()?, r.row()?]))?,
        };
        r.0.is_empty().then_some(proof)
    }
}

fn put_fp(out: &mut Vec<u8>, x: &Fp) {
    out.extend(x.to_u32().to_le_bytes());
}

fn put_fp4(out: &mut Vec<u8>, x: &Fp4) {
    x.0.iter().for_each(|c| put_fp(out, c));
}

fn put_hash(out: &mut Vec<u8>, hash: &[u8; 32]) {
    out.extend(hash);
}

fn put_vec<T>(out: &mut Vec<u8>, xs: &[T], put: impl Fn(&mut Vec<u8>, &T)) {
    let len = u32::try_from(xs.len()).expect("every Vec has at most u32::MAX elements");
    out.extend(len.to_le_bytes());
    xs.iter().for_each(|x| put(out, x));
}

/// The bytes not yet parsed.
struct Reader<'a>(&'a [u8]);

impl Reader<'_> {
    fn take<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (head, rest) = self.0.split_first_chunk()?;
        self.0 = rest;
        Some(*head)
    }

    fn fp(&mut self) -> Option<Fp> {
        let x = u32::from_le_bytes(self.take()?);
        (x < P).then(|| Fp::from_u32(x))
    }

    fn fp4(&mut self) -> Option<Fp4> {
        Some(Fp4([self.fp()?, self.fp()?, self.fp()?, self.fp()?]))
    }

    fn hash(&mut self) -> Option<[u8; 32]> {
        self.take()
    }

    /// A u32 length, then that many elements. Every element takes at least 4 bytes, so a length
    /// too large for the input fails within (bytes left)/4 + 1 reads, and nothing is allocated
    /// from it up front.
    fn vec<T>(&mut self, mut read: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let len = u32::from_le_bytes(self.take()?);
        let mut xs = Vec::new();
        for _ in 0..len {
            xs.push(read(self)?);
        }
        Some(xs)
    }

    fn row(&mut self) -> Option<RowOpening> {
        let row = self.vec(Self::fp)?;
        Some(RowOpening {
            row,
            path: self.vec(Self::hash)?,
        })
    }
}
