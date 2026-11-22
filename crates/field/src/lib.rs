//! The BabyBear prime field `Fp`, p = 15·2²⁷ + 1, stored in Montgomery form, and
//! its quartic extension `Fp4 = Fp[X]/(X⁴ − 11)`.

use std::array;
use std::fmt;
use std::ops::{Add, Mul, Neg, Sub};

/// The BabyBear modulus p = 2³¹ − 2²⁷ + 1 = 15·2²⁷ + 1.
pub const P: u32 = 0x7800_0001;
const P_INV: u32 = 0x8800_0001; // p⁻¹ mod 2³²

/// x·2⁻³² mod p for x < p·2³²; the result is < p.
fn monty_reduce(x: u64) -> u32 {
    let t = (x as u32).wrapping_mul(P_INV);
    let u = t as u64 * P as u64;
    // x ≡ u (mod 2³²) and both high halves are < p, so (x − u)/2³² = x_hi − u_hi ∈ (−p, p).
    let (x_hi, u_hi) = ((x >> 32) as u32, (u >> 32) as u32);
    if x_hi >= u_hi {
        x_hi - u_hi
    } else {
        x_hi + P - u_hi
    }
}

/// An element of Fp, held in Montgomery form x·2³² mod p, always below p. The
/// form is canonical, so the derived `Eq` is field equality.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Fp(u32);

impl Fp {
    /// The additive identity.
    pub const ZERO: Fp = Fp(0);
    /// The multiplicative identity.
    pub const ONE: Fp = Fp::from_u32(1);
    /// A generator of the multiplicative group, which has order p − 1.
    pub const GENERATOR: Fp = Fp::from_u32(31);
    /// The largest k with 2^k | p − 1.
    pub const TWO_ADICITY: usize = 27;

    /// The element x mod p; reduces any u32.
    pub const fn from_u32(x: u32) -> Fp {
        Fp((((x as u64) << 32) % P as u64) as u32)
    }

    /// The canonical representative in [0, p).
    pub fn to_u32(self) -> u32 {
        monty_reduce(self.0 as u64)
    }

    /// self^e by square-and-multiply.
    pub fn pow(self, mut e: u64) -> Fp {
        let (mut base, mut acc) = (self, Fp::ONE);
        while e > 0 {
            if e & 1 == 1 {
                acc = acc * base;
            }
            base = base * base;
            e >>= 1;
        }
        acc
    }

    /// self^(p−2), the Fermat inverse; 0 maps to 0, consistent with `batch_inverse`.
    pub fn inverse(self) -> Fp {
        self.pow(P as u64 - 2)
    }

    /// Inverts every element with a single `inverse` call (Montgomery's trick); zeros map to zero.
    pub fn batch_inverse(xs: &[Fp]) -> Vec<Fp> {
        // out[i] = product of the nonzero xs[..i]; skipping zeros keeps prod invertible.
        let mut out = Vec::with_capacity(xs.len());
        let mut prod = Fp::ONE;
        for &x in xs {
            out.push(prod);
            if x != Fp::ZERO {
                prod = prod * x;
            }
        }
        // Walking back, inv = (product of the nonzero xs[..=i])⁻¹, so xs[i]⁻¹ = out[i]·inv.
        let mut inv = prod.inverse();
        for (o, &x) in out.iter_mut().zip(xs).rev() {
            if x == Fp::ZERO {
                *o = Fp::ZERO;
            } else {
                *o = *o * inv;
                inv = inv * x;
            }
        }
        out
    }

    /// GENERATOR^((p−1)/2^k), a primitive 2^k-th root of unity, for k ≤ TWO_ADICITY.
    pub fn two_adic_root(k: usize) -> Fp {
        assert!(k <= Fp::TWO_ADICITY);
        Fp::GENERATOR.pow(((P - 1) >> k) as u64)
    }
}

// By hand: a derived Debug would print the Montgomery form.
impl fmt::Debug for Fp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.to_u32(), f)
    }
}

impl Add for Fp {
    type Output = Fp;
    fn add(self, rhs: Fp) -> Fp {
        let s = self.0 + rhs.0; // < 2p < 2³²
        Fp(if s >= P { s - P } else { s })
    }
}

impl Sub for Fp {
    type Output = Fp;
    fn sub(self, rhs: Fp) -> Fp {
        let (a, b) = (self.0, rhs.0);
        Fp(if a >= b { a - b } else { a + P - b })
    }
}

impl Neg for Fp {
    type Output = Fp;
    fn neg(self) -> Fp {
        Fp::ZERO - self
    }
}

impl Mul for Fp {
    type Output = Fp;
    fn mul(self, rhs: Fp) -> Fp {
        Fp(monty_reduce(self.0 as u64 * rhs.0 as u64)) // product < p² < p·2³²
    }
}

const W: Fp = Fp::from_u32(11); // X⁴ = W in Fp4

/// c0 + c1·X + c2·X² + c3·X³ in Fp[X]/(X⁴ − 11), the field where every challenge
/// and out-of-domain point lives.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fp4(pub [Fp; 4]);

impl Fp4 {
    /// The additive identity.
    pub const ZERO: Fp4 = Fp4([Fp::ZERO; 4]);
    /// The multiplicative identity.
    pub const ONE: Fp4 = Fp4::from_u32(1);

    /// x mod p, embedded as the constant coefficient.
    pub const fn from_u32(x: u32) -> Fp4 {
        Fp4([Fp::from_u32(x), Fp::ZERO, Fp::ZERO, Fp::ZERO])
    }

    /// self^e by square-and-multiply; e is u128 since the Fermat exponent p⁴ − 2 has 124 bits.
    pub fn pow(self, mut e: u128) -> Fp4 {
        let (mut base, mut acc) = (self, Fp4::ONE);
        while e > 0 {
            if e & 1 == 1 {
                acc = acc * base;
            }
            base = base * base;
            e >>= 1;
        }
        acc
    }

    /// self^(p⁴−2), the Fermat inverse; 0 maps to 0.
    pub fn inverse(self) -> Fp4 {
        self.pow((P as u128).pow(4) - 2)
    }
}

impl From<Fp> for Fp4 {
    fn from(x: Fp) -> Fp4 {
        Fp4([x, Fp::ZERO, Fp::ZERO, Fp::ZERO])
    }
}

impl Add for Fp4 {
    type Output = Fp4;
    fn add(self, rhs: Fp4) -> Fp4 {
        Fp4(array::from_fn(|i| self.0[i] + rhs.0[i]))
    }
}

impl Sub for Fp4 {
    type Output = Fp4;
    fn sub(self, rhs: Fp4) -> Fp4 {
        Fp4(array::from_fn(|i| self.0[i] - rhs.0[i]))
    }
}

impl Neg for Fp4 {
    type Output = Fp4;
    fn neg(self) -> Fp4 {
        Fp4(self.0.map(|c| -c))
    }
}

impl Mul for Fp4 {
    type Output = Fp4;
    fn mul(self, rhs: Fp4) -> Fp4 {
        let ([a0, a1, a2, a3], [b0, b1, b2, b3]) = (self.0, rhs.0);
        // The schoolbook product, reduced by X^(4+i) = W·X^i.
        Fp4([
            a0 * b0 + W * (a1 * b3 + a2 * b2 + a3 * b1),
            a0 * b1 + a1 * b0 + W * (a2 * b3 + a3 * b2),
            a0 * b2 + a1 * b1 + a2 * b0 + W * (a3 * b3),
            a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0,
        ])
    }
}

impl Add<Fp> for Fp4 {
    type Output = Fp4;
    fn add(self, rhs: Fp) -> Fp4 {
        let [c0, c1, c2, c3] = self.0;
        Fp4([c0 + rhs, c1, c2, c3])
    }
}

impl Sub<Fp> for Fp4 {
    type Output = Fp4;
    fn sub(self, rhs: Fp) -> Fp4 {
        let [c0, c1, c2, c3] = self.0;
        Fp4([c0 - rhs, c1, c2, c3])
    }
}

impl Mul<Fp> for Fp4 {
    type Output = Fp4;
    fn mul(self, rhs: Fp) -> Fp4 {
        Fp4(self.0.map(|c| c * rhs))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
    fn constants() {
        assert_eq!(P.wrapping_mul(P_INV), 1);
        // p − 1 = 2²⁷·3·5, so g has order p − 1 iff g^((p−1)/q) ≠ 1 for q = 2, 3, 5.
        assert_eq!(P - 1, 15 << Fp::TWO_ADICITY);
        for q in [2, 3, 5] {
            assert_ne!(Fp::GENERATOR.pow((P as u64 - 1) / q), Fp::ONE);
        }
        assert_eq!(Fp::two_adic_root(0), Fp::ONE);
        for k in 1..=Fp::TWO_ADICITY {
            assert_eq!(Fp::two_adic_root(k).pow(1 << (k - 1)), -Fp::ONE);
        }
        // 11 is a non-residue and p ≡ 1 (mod 4), so X⁴ − 11 is irreducible. Fermat-inverse
        // tests cannot catch a reducible modulus: if X⁴ − 11 split into linear or quadratic
        // factors, every unit of the quotient ring would still satisfy a^(p⁴−1) = 1.
        assert_eq!(W.pow((P as u64 - 1) / 2), -Fp::ONE);
    }

    #[test]
    fn fp_matches_integer_arithmetic() {
        // Field laws hold in any representation, so they would miss a wrong Montgomery
        // conversion; compare with plain integers mod p.
        let mut rng = Rng(1);
        let mut xs = vec![0, 1, P - 1, P, P + 1, u32::MAX];
        xs.extend((0..10).map(|_| rng.u32()));
        let p = P as u64;
        for &x in &xs {
            let (a, xr) = (Fp::from_u32(x), x as u64 % p);
            assert_eq!(a.to_u32() as u64, xr);
            assert_eq!((-a).to_u32() as u64, (p - xr) % p);
            for &y in &xs {
                let (b, yr) = (Fp::from_u32(y), y as u64 % p);
                assert_eq!((a + b).to_u32() as u64, (xr + yr) % p);
                assert_eq!((a - b).to_u32() as u64, (xr + p - yr) % p);
                assert_eq!((a * b).to_u32() as u64, xr * yr % p);
            }
        }
    }

    #[test]
    fn fp_field_laws() {
        let mut rng = Rng(2);
        let mut s = vec![Fp::ZERO, Fp::ONE, -Fp::ONE];
        s.extend((0..13).map(|_| rng.fp()));
        for &a in &s {
            assert_eq!(a + Fp::ZERO, a);
            assert_eq!(a * Fp::ONE, a);
            assert_eq!(a + -a, Fp::ZERO);
            if a != Fp::ZERO {
                assert_eq!(a * a.inverse(), Fp::ONE);
            }
            for &b in &s {
                assert_eq!(a + b, b + a);
                assert_eq!(a * b, b * a);
                assert_eq!(a - b, a + -b);
                for &c in &s {
                    assert_eq!((a + b) + c, a + (b + c));
                    assert_eq!((a * b) * c, a * (b * c));
                    assert_eq!(a * (b + c), a * b + a * c);
                }
            }
        }
        assert_eq!(Fp::ZERO.inverse(), Fp::ZERO);
    }

    #[test]
    fn fp4_field_laws() {
        let mut rng = Rng(3);
        let x = Fp4([Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO]); // the indeterminate X
        let mut s = vec![Fp4::ZERO, Fp4::ONE, -Fp4::ONE, x, Fp4([-Fp::ONE; 4])];
        s.extend((0..11).map(|_| rng.fp4()));
        for &a in &s {
            let y = rng.fp();
            assert_eq!(a + y, a + Fp4::from(y));
            assert_eq!(a - y, a - Fp4::from(y));
            assert_eq!(a * y, a * Fp4::from(y));
            assert_eq!(a + Fp4::ZERO, a);
            assert_eq!(a * Fp4::ONE, a);
            assert_eq!(a + -a, Fp4::ZERO);
            if a != Fp4::ZERO {
                assert_eq!(a * a.inverse(), Fp4::ONE);
            }
            for &b in &s {
                assert_eq!(a + b, b + a);
                assert_eq!(a * b, b * a);
                assert_eq!(a - b, a + -b);
                for &c in &s {
                    assert_eq!((a + b) + c, a + (b + c));
                    assert_eq!((a * b) * c, a * (b * c));
                    assert_eq!(a * (b + c), a * b + a * c);
                }
            }
        }
        assert_eq!(Fp4::ZERO.inverse(), Fp4::ZERO);
    }

    #[test]
    fn batch_inverse_matches_inverse() {
        let mut rng = Rng(4);
        let mut xs: Vec<Fp> = (0..16).map(|_| rng.fp()).collect();
        // Zeros at both ends and two adjacent ones in the middle.
        for i in [0, 7, 8, 15] {
            xs[i] = Fp::ZERO;
        }
        let expected: Vec<Fp> = xs.iter().map(|x| x.inverse()).collect();
        assert_eq!(Fp::batch_inverse(&xs), expected);
        assert!(Fp::batch_inverse(&[]).is_empty());
        assert_eq!(Fp::batch_inverse(&[Fp::ZERO; 3]), [Fp::ZERO; 3]);
    }

    #[test]
    fn fp4_mul_matches_schoolbook() {
        let mut rng = Rng(5);
        let eleven = Fp::from_u32(11);
        for _ in 0..100 {
            let (a, b) = (rng.fp4(), rng.fp4());
            let mut c = [Fp::ZERO; 7];
            for i in 0..4 {
                for j in 0..4 {
                    c[i + j] = c[i + j] + a.0[i] * b.0[j];
                }
            }
            for i in 0..3 {
                c[i] = c[i] + eleven * c[i + 4]; // X^(4+i) = 11·X^i
            }
            assert_eq!(a * b, Fp4([c[0], c[1], c[2], c[3]]));
        }
    }
}
