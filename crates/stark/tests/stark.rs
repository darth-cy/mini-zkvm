//! The STARK on two toy AIRs: Fibonacci, with first-row, transition and last-row constraints and a
//! public result, and a LogUp range check against a sparse public table. Honest proofs verify,
//! the pre-check names the first failure, and cheating provers, flipped bytes and wrong lengths
//! are rejected.

use field::Fp;
use poly::{Matrix, Selectors};
use stark::air::{Air, Field};
use stark::prover::{Proof, ProveError, prove, prove_unchecked};
use stark::transcript::Transcript;
use stark::verifier::{VerifyError, verify};
use std::time::Instant;

/// Columns (a, b), from (0, 1) on the first row, then (a, b) → (b, a + b); b on the last row is
/// `result`.
struct Fibonacci {
    result: Fp,
}

impl Air for Fibonacci {
    fn width(&self) -> usize {
        2
    }

    fn public_columns(&self) -> Vec<Vec<(usize, Fp)>> {
        Vec::new()
    }

    fn eval<F: Field>(&self, local: &[F], next: &[F], _: &[F], sel: &Selectors<F>) -> Vec<F> {
        let ([a, b], [a_next, b_next]) = ([local[0], local[1]], [next[0], next[1]]);
        vec![
            sel.is_first * a,
            sel.is_first * (b - F::from(Fp::ONE)),
            sel.is_transition * (a_next - b),
            sel.is_transition * (b_next - a - b),
            sel.is_last * (b - F::from(self.result)),
        ]
    }

    fn interactions<F: Field>(&self, _: &[F], _: &[F]) -> Vec<(F, Vec<F>)> {
        Vec::new()
    }
}

/// The Fibonacci AIR on n rows with the true result, and its trace's values, row by row.
fn fibonacci(n: usize) -> (Fibonacci, Vec<Fp>) {
    let mut values = vec![Fp::ZERO, Fp::ONE];
    for r in 1..n {
        let (a, b) = (values[2 * r - 2], values[2 * r - 1]);
        values.extend([b, a + b]);
    }
    let result = values[2 * n - 1];
    (Fibonacci { result }, values)
}

/// The range check's bus tag.
const TAG: u32 = 7;

/// Columns [v, w, mult] and one public column, the table T, which holds r on each row r < R =
/// `bound` and 0 on the rest. Each row looks up v and w, and supplies its table entry mult times:
/// (1, [TAG, v]), (1, [TAG, w]) and (−mult, [TAG, T]). Three interactions give the bus a paired
/// helper, for v and w, and a lone one, for T, so both helper forms are exercised. There are no
/// `eval` constraints.
struct RangeCheck {
    bound: u32,
}

impl Air for RangeCheck {
    fn width(&self) -> usize {
        3
    }

    fn public_columns(&self) -> Vec<Vec<(usize, Fp)>> {
        let table = (0..self.bound).map(|r| (r as usize, Fp::from_u32(r)));
        vec![table.collect()]
    }

    fn eval<F: Field>(&self, _: &[F], _: &[F], _: &[F], _: &Selectors<F>) -> Vec<F> {
        Vec::new()
    }

    fn interactions<F: Field>(&self, local: &[F], public: &[F]) -> Vec<(F, Vec<F>)> {
        let [zero, one, tag] = [0, 1, TAG].map(|x| F::from(Fp::from_u32(x)));
        vec![
            (one, vec![tag, local[0]]),
            (one, vec![tag, local[1]]),
            (zero - local[2], vec![tag, public[0]]),
        ]
    }
}

impl RangeCheck {
    /// The trace with (v, w) = `pairs[r]` on row r. mult(r) counts the occurrences of r among all
    /// the values for r < R, and is 0 on every other row, so the rows past the table contribute
    /// nothing.
    fn trace(&self, pairs: &[[u32; 2]]) -> Matrix {
        let mut mult = vec![0; pairs.len()];
        for &x in pairs.as_flattened().iter().filter(|&&x| x < self.bound) {
            mult[x as usize] += 1;
        }
        let rows = pairs.iter().zip(mult).flat_map(|(&[v, w], m)| [v, w, m]);
        Matrix::new(3, rows.map(Fp::from_u32).collect())
    }
}

/// xorshift64.
struct Rng(u64);

impl Rng {
    /// A value in [0, bound).
    fn below(&mut self, bound: u32) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % u64::from(bound)) as u32
    }
}

/// The range check for R = `bound`, and n pairs (v, w), uniform in [0, R)², from xorshift64 with
/// this seed.
fn range_check(n: usize, bound: u32, seed: u64) -> (RangeCheck, Vec<[u32; 2]>) {
    let mut rng = Rng(seed);
    let mut value = || rng.below(bound);
    let pairs = (0..n).map(|_| [value(), value()]).collect();
    (RangeCheck { bound }, pairs)
}

/// A transcript seeded with the statement, the AIR's public scalar: Fibonacci's result, or R.
fn transcript(statement: Fp) -> Transcript {
    let mut t = Transcript::new();
    t.absorb_fp(b"statement", &[statement]);
    t
}

/// `prove`'s proof of `trace` for `air`, after checking that its bytes parse back to it and that
/// it verifies.
fn honest<A: Air>(air: &A, trace: &Matrix, statement: Fp) -> Proof {
    let proof = prove(air, trace, &mut transcript(statement)).unwrap();
    assert_eq!(Proof::from_bytes(&proof.to_bytes()).as_ref(), Some(&proof));
    let verdict = verify(air, trace.height(), &proof, &mut transcript(statement));
    assert_eq!(verdict, Ok(()));
    proof
}

/// `verify`'s verdict on `prove_unchecked`'s proof of `trace` for `air`.
fn unchecked<A: Air>(air: &A, trace: &Matrix, statement: Fp) -> Result<(), VerifyError> {
    let proof = prove_unchecked(air, trace, &mut transcript(statement));
    verify(air, trace.height(), &proof, &mut transcript(statement))
}

#[test]
fn honest_proofs_verify() {
    let (air, values) = fibonacci(64);
    honest(&air, &Matrix::new(2, values), air.result);
    let (air, pairs) = range_check(64, 16, 1);
    honest(&air, &air.trace(&pairs), Fp::from_u32(air.bound));
}

#[test]
fn the_pre_check_reports_the_first_failure() {
    let n = 64;
    let (air, values) = fibonacci(n);
    let refusal = |air: &Fibonacci, values| {
        prove(air, &Matrix::new(2, values), &mut transcript(air.result)).unwrap_err()
    };
    // Cell i is column c of row r. Changing it breaks row r − 1's transition first when r ≥ 1:
    // a_next = b (constraint 2) or b_next = a + b (constraint 3). Row r's own failures come later.
    // On row 0 it breaks is_first·a or is_first·(b − 1), constraint c, ahead of the transitions.
    for i in 0..2 * n {
        let (r, c) = (i / 2, i % 2);
        let mut bad = values.clone();
        bad[i] = bad[i] + Fp::ONE;
        let (row, constraint) = if r == 0 { (0, c) } else { (r - 1, 2 + c) };
        let refused = refusal(&air, bad);
        assert_eq!(refused, ProveError::Constraint { row, constraint });
    }
    // A wrong result breaks only is_last·(b − result).
    let (result, row, constraint) = (air.result + Fp::ONE, n - 1, 4);
    let refused = refusal(&Fibonacci { result }, values);
    assert_eq!(refused, ProveError::Constraint { row, constraint });
    // mult counts only the values in the table, so 1000's tuple is the one left unbalanced.
    let (air, mut pairs) = range_check(n, 16, 2);
    pairs[5][0] = 1000;
    let mut t = transcript(Fp::from_u32(air.bound));
    let refused = prove(&air, &air.trace(&pairs), &mut t).unwrap_err();
    let tuple = vec![Fp::from_u32(TAG), Fp::from_u32(1000)];
    assert_eq!(refused, ProveError::Bus { tuple });
}

#[test]
fn cheating_provers_fail_at_zeta() {
    let n = 64;
    let (air, values) = fibonacci(n);
    let trace = Matrix::new(2, values);
    let result = air.result + Fp::ONE;
    let wrong = Fibonacci { result };
    // A trace that breaks a constraint or the bus has no quotient polynomial, so the truncated
    // chunks that the unchecked prover commits miss the identity at ζ.
    let verdict = unchecked(&wrong, &trace, wrong.result);
    assert_eq!(verdict, Err(VerifyError::Zeta));
    let (range, mut pairs) = range_check(n, 16, 3);
    pairs[5][0] = 1000;
    let verdict = unchecked(&range, &range.trace(&pairs), Fp::from_u32(range.bound));
    assert_eq!(verdict, Err(VerifyError::Zeta));
    // An honest proof, checked against a wrong statement.
    let proof = honest(&air, &trace, air.result);
    let verdict = verify(&wrong, n, &proof, &mut transcript(wrong.result));
    assert_eq!(verdict, Err(VerifyError::Zeta));
}

#[test]
fn flipped_bytes_fail() {
    let n = 64;
    let (air, pairs) = range_check(n, 16, 4);
    let statement = Fp::from_u32(air.bound);
    let proof = honest(&air, &air.trace(&pairs), statement);
    let bytes = proof.to_bytes();
    // Whether the bytes with bit 0 of byte i flipped fail to parse or to verify.
    let rejected = |i: usize| {
        let mut bad = bytes.clone();
        bad[i] ^= 1;
        let parsed = Proof::from_bytes(&bad);
        parsed.is_none_or(|p| verify(&air, n, &p, &mut transcript(statement)).is_err())
    };
    // The little-endian u32 in the first 4 bytes.
    let word = |b: &[u8]| u32::from_le_bytes(b[..4].try_into().unwrap());
    // Offsets in the layout of `Proof::to_bytes`, where a Vec is its u32 length, then its elements.
    let zeta = 96;
    let zeta_next = zeta + 4 + 16 * proof.zeta.len();
    let fri_roots = zeta_next + 4 + 16 * proof.zeta_next.len();
    let final_value = fri_roots + 4 + 32 * proof.fri.roots.len();
    let fri_queries = final_value + 16;
    // FRI query 0's opening in layer 0, and the main row of trace query 0.
    let (opening, fri_opening) = (fri_queries + 8, &proof.fri.queries[0][0]);
    let fri_sizes = proof.fri.queries.iter().map(|query| {
        let openings = query.iter().map(|o| 32 + 4 + 32 * o.path.len());
        4 + openings.sum::<usize>()
    });
    let mut row = fri_queries + 4 + fri_sizes.sum::<usize>() + 4;
    // Each flip target, with the u32 that its first 4 bytes hold, which pins the offset.
    let mut targets = vec![
        (0, word(&proof.roots[0])),
        (32, word(&proof.roots[1])),
        (64, word(&proof.roots[2])),
        (zeta, proof.zeta.len() as u32),
        (zeta + 4, proof.zeta[0].0[0].to_u32()),
        (zeta_next, proof.zeta_next.len() as u32),
        (zeta_next + 4, proof.zeta_next[0].0[0].to_u32()),
        (fri_roots + 4, word(&proof.fri.roots[0])),
        (final_value, proof.fri.final_value.0[0].to_u32()),
        (opening, fri_opening.pair[0].0[0].to_u32()),
        (opening + 32 + 4, word(&fri_opening.path[0])),
    ];
    // Each tree's row length, its first value and its first path hash.
    for o in &proof.queries[0] {
        let path = row + 4 + 4 * o.row.len();
        targets.extend([
            (row, o.row.len() as u32),
            (row + 4, o.row[0].to_u32()),
            (path + 4, word(&o.path[0])),
        ]);
        row = path + 4 + 32 * o.path.len();
    }
    for (i, expected) in targets {
        assert_eq!(word(&bytes[i..]), expected, "misplaced byte {i}");
        assert!(rejected(i), "flipping byte {i} was accepted");
    }
    for i in (0..bytes.len()).step_by(97) {
        assert!(rejected(i), "flipping byte {i} was accepted");
    }
    assert_eq!(Proof::from_bytes(&bytes[..bytes.len() - 1]), None);
    assert_eq!(Proof::from_bytes(&[&bytes[..], &[0]].concat()), None);
}

#[test]
fn wrong_lengths_are_malformed() {
    let n = 64;
    let (air, pairs) = range_check(n, 16, 5);
    let statement = Fp::from_u32(air.bound);
    let proof = honest(&air, &air.trace(&pairs), statement);
    // Each removes one element: a query, a value of each of query 0's rows, a value at ζ, at ζω.
    let removals: [fn(&mut Proof); 6] = [
        |p| _ = p.queries.pop(),
        |p| _ = p.queries[0][0].row.pop(),
        |p| _ = p.queries[0][1].row.pop(),
        |p| _ = p.queries[0][2].row.pop(),
        |p| _ = p.zeta.pop(),
        |p| _ = p.zeta_next.pop(),
    ];
    for remove in removals {
        let mut bad = proof.clone();
        remove(&mut bad);
        let verdict = verify(&air, n, &bad, &mut transcript(statement));
        assert_eq!(verdict, Err(VerifyError::Malformed));
    }
}

/// Proves and verifies `trace` for `air`, and prints both times and the proof's size.
fn time<A: Air>(name: &str, air: &A, trace: &Matrix, statement: Fp) {
    let start = Instant::now();
    let proof = prove(air, trace, &mut transcript(statement)).unwrap();
    let proved = start.elapsed();
    let start = Instant::now();
    let verdict = verify(air, trace.height(), &proof, &mut transcript(statement));
    let verified = start.elapsed();
    assert_eq!(verdict, Ok(()));
    let bytes = proof.to_bytes().len();
    println!("{name}: prove {proved:?}, verify {verified:?}, {bytes} bytes");
}

#[test]
#[ignore = "timing: cargo test -p stark --release -- --ignored --nocapture"]
fn timing() {
    for log_n in [10, 14] {
        let (air, values) = fibonacci(1 << log_n);
        let name = format!("Fibonacci, n = 2^{log_n}");
        time(&name, &air, &Matrix::new(2, values), air.result);
    }
    let (air, pairs) = range_check(1 << 14, 256, 6);
    let name = "range check, n = 2^14, R = 256";
    time(name, &air, &air.trace(&pairs), Fp::from_u32(air.bound));
}
