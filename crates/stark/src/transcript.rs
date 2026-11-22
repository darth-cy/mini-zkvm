//! The Fiat–Shamir transcript: a SHA-256 hash chain over a 32-byte state that starts as 32 zero
//! bytes. Every absorb and every squeeze replaces the state with a hash of it, so the state
//! commits to everything before it, in order. Prover and verifier draw all randomness through
//! this API, in the same order, and never before everything a challenge must depend on has been
//! absorbed.

use crate::hash::Sha256;
use field::{Fp, Fp4, P};
use std::array;

/// A transcript, from which the prover and the verifier each derive the same challenges.
pub struct Transcript {
    state: [u8; 32],
}

impl Transcript {
    /// The empty transcript, whose state is 32 zero bytes.
    pub fn new() -> Transcript {
        Transcript { state: [0; 32] }
    }

    /// state ← H(state ‖ 0x00 ‖ |label| ‖ label ‖ |bytes| ‖ bytes), with each length as an
    /// 8-byte little-endian u64. With the lengths the input parses uniquely, so two different
    /// (label, bytes) pairs never hash the same bytes. Without |label|, absorb(b"x", &[0]) and
    /// absorb(b"x\x01", &[]) would collide. The 0x00 here and the 0x01 of a squeeze keep absorbs
    /// and squeezes apart.
    pub fn absorb(&mut self, label: &[u8], bytes: &[u8]) {
        let mut hasher = Sha256::new();
        hasher.update(&self.state);
        hasher.update(&[0x00]);
        for part in [label, bytes] {
            hasher.update(&(part.len() as u64).to_le_bytes());
            hasher.update(part);
        }
        self.state = hasher.finalize();
    }

    /// One `absorb` of 4·xs.len() bytes: each element's canonical value (`Fp::to_u32`) as 4
    /// little-endian bytes, the same encoding as a Merkle leaf's row.
    pub fn absorb_fp(&mut self, label: &[u8], xs: &[Fp]) {
        let bytes: Vec<u8> = xs.iter().flat_map(|x| x.to_u32().to_le_bytes()).collect();
        self.absorb(label, &bytes);
    }

    /// `absorb_fp` of the flattened slice, each element's coefficients c₀, c₁, c₂, c₃ in order:
    /// one `absorb` of 16·xs.len() bytes.
    pub fn absorb_fp4(&mut self, label: &[u8], xs: &[Fp4]) {
        let flat: Vec<Fp> = xs.iter().flat_map(|x| x.0).collect();
        self.absorb_fp(label, &flat);
    }

    /// One `absorb` of the root's 32 bytes.
    pub fn absorb_root(&mut self, label: &[u8], root: &[u8; 32]) {
        self.absorb(label, root);
    }

    /// A uniform element of Fp: squeeze, keep the low 31 bits, and while the result is ≥ p,
    /// reject it and squeeze again. Rejecting, rather than reducing mod p, makes it exactly
    /// uniform.
    pub fn challenge_fp(&mut self) -> Fp {
        loop {
            let x = self.squeeze() & 0x7fff_ffff;
            if x < P {
                return Fp::from_u32(x);
            }
        }
    }

    /// A uniform element of Fp4: four `challenge_fp` calls, for c₀, c₁, c₂, c₃ in order.
    pub fn challenge_fp4(&mut self) -> Fp4 {
        Fp4(array::from_fn(|_| self.challenge_fp())) // from_fn goes in ascending index order
    }

    /// A uniform index in [0, n), for a power of two n with n − 1 ≤ u32::MAX: one squeeze,
    /// masked by n − 1.
    pub fn challenge_index(&mut self, n: usize) -> usize {
        assert!(n.is_power_of_two() && n - 1 <= u32::MAX as usize);
        (self.squeeze() & (n - 1) as u32) as usize
    }

    /// state ← H(state ‖ 0x01); returns the first 4 bytes of the new state as a little-endian u32.
    fn squeeze(&mut self) -> u32 {
        let mut hasher = Sha256::new();
        hasher.update(&self.state);
        hasher.update(&[0x01]);
        self.state = hasher.finalize();
        u32::from_le_bytes(self.state[..4].try_into().unwrap())
    }
}

impl Default for Transcript {
    fn default() -> Transcript {
        Transcript::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::sha256;

    /// The challenges drawn before the absorbs under test, and the 8 drawn after them.
    type Draws = ((Fp, Fp4, usize), Vec<Fp4>);

    /// A short protocol: typed absorbs, one challenge of each kind, then `absorbs` in order,
    /// then 8 Fp4 challenges.
    fn run(absorbs: &[(&[u8], &[u8])]) -> Draws {
        let mut t = Transcript::new();
        t.absorb_root(b"root", &[7; 32]);
        t.absorb_fp(b"values", &[Fp::from_u32(1), Fp::from_u32(P - 1)]);
        t.absorb_fp4(b"point", &[Fp4([1, 2, 3, 4].map(Fp::from_u32))]);
        let before = (
            t.challenge_fp(),
            t.challenge_fp4(),
            t.challenge_index(1 << 12),
        );
        for &(label, bytes) in absorbs {
            t.absorb(label, bytes);
        }
        (before, (0..8).map(|_| t.challenge_fp4()).collect())
    }

    /// Asserts that b drew the same challenges as a before the absorbs under test, and a different
    /// one at each position after. Only Fp4 challenges are compared after, since indices drawn
    /// from a small range collide by chance.
    fn assert_diverge(a: &Draws, b: &Draws) {
        assert_eq!(a.0, b.0);
        assert!(a.1.iter().zip(&b.1).all(|(x, y)| x != y));
    }

    #[test]
    fn same_absorbs_give_same_challenges() {
        let absorbs: &[(&[u8], &[u8])] = &[(b"x", b"hello"), (b"y", b"world")];
        assert_eq!(run(absorbs), run(absorbs));
    }

    #[test]
    fn changing_one_absorbed_byte_changes_every_later_challenge() {
        let base = run(&[(b"x", b"hello"), (b"y", b"world")]);
        for i in 0..5 {
            let mut changed = *b"hello";
            changed[i] ^= 1;
            assert_diverge(&base, &run(&[(b"x", &changed), (b"y", b"world")]));
        }
    }

    #[test]
    fn swapping_two_absorbs_changes_every_later_challenge() {
        let base = run(&[(b"x", b"hello"), (b"y", b"world")]);
        assert_diverge(&base, &run(&[(b"y", b"world"), (b"x", b"hello")]));
    }

    #[test]
    fn moving_a_byte_between_label_and_bytes_changes_every_later_challenge() {
        assert_diverge(&run(&[(b"x", &[0])]), &run(&[(b"x\x01", &[])]));
    }

    #[test]
    fn absorbs_and_squeezes_follow_the_documented_encoding() {
        // absorb_fp4 of 1 + 2X + 3X² + (p − 1)X³ into the empty transcript.
        let mut t = Transcript::new();
        t.absorb_fp4(b"c", &[Fp4([1, 2, 3, P - 1].map(Fp::from_u32))]);
        let coeffs = [1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0x78];
        let input: [&[u8]; 6] = [
            &[0; 32],
            &[0x00],
            &1u64.to_le_bytes(),
            b"c",
            &16u64.to_le_bytes(),
            &coeffs,
        ];
        let mut state = sha256(&input.concat());
        assert_eq!(t.state, state);
        // Replay the squeezes: state ← H(state ‖ 0x01), then its first 4 bytes, little-endian.
        let mut squeeze = || {
            state = sha256(&[&state[..], &[0x01]].concat());
            u32::from_le_bytes(state[..4].try_into().unwrap())
        };
        // An Fp challenge keeps the low 31 bits and skips values ≥ p, about 1 squeeze in 16.
        let (mut fps, mut rejected) = (Vec::new(), 0);
        while fps.len() < 64 {
            match squeeze() & 0x7fff_ffff {
                x if x < P => fps.push(Fp::from_u32(x)),
                _ => rejected += 1,
            }
        }
        let index = (squeeze() & 0xfff) as usize;
        assert!(rejected > 0);
        let mut drawn: Vec<Fp> = (0..60).map(|_| t.challenge_fp()).collect();
        drawn.extend(t.challenge_fp4().0);
        assert_eq!(drawn, fps);
        assert_eq!(t.challenge_index(1 << 12), index);
    }
}
