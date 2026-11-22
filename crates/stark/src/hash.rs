//! SHA-256, from FIPS 180-4. A message is any byte string, and its digest is the 32 bytes
//! H₀ ‖ H₁ ‖ … ‖ H₇ of the final hash value, each word big-endian.

/// The round constants K₀ … K₆₃ (FIPS 180-4 §4.2.2): the first 32 bits of the fractional parts
/// of the cube roots of the first 64 primes.
const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// The initial hash value H⁽⁰⁾ (FIPS 180-4 §5.3.3): the first 32 bits of the fractional parts
/// of the square roots of the first 8 primes.
const H0: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

/// The SHA-256 digest of `data`: `Sha256::new`, then `update`, then `finalize`.
pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update(data);
    hasher.finalize()
}

/// An incremental SHA-256 hasher. The digest depends only on the concatenation of the bytes
/// passed to `update`, not on how they were split.
pub struct Sha256 {
    /// The hash value H⁽ⁱ⁾ after the i blocks compressed so far.
    state: [u32; 8],
    /// The block being filled; its first len mod 64 bytes are not yet compressed.
    block: [u8; 64],
    /// The number of bytes passed to `update` so far.
    len: u64,
}

impl Sha256 {
    /// A hasher that has seen no bytes; its state is H⁽⁰⁾.
    pub fn new() -> Sha256 {
        Sha256 {
            state: H0,
            block: [0; 64],
            len: 0,
        }
    }

    /// Appends `data` to the message, compressing each block as it fills.
    pub fn update(&mut self, mut data: &[u8]) {
        while !data.is_empty() {
            let fill = (self.len % 64) as usize;
            let n = data.len().min(64 - fill);
            self.block[fill..fill + n].copy_from_slice(&data[..n]);
            self.len += n as u64;
            data = &data[n..];
            if fill + n == 64 {
                compress(&mut self.state, &self.block);
            }
        }
    }

    /// The digest H₀ ‖ … ‖ H₇, each word big-endian. The padding (§5.1.1) goes through `update`
    /// like the message: the byte 0x80, then zero bytes until len ≡ 56 (mod 64), then the message
    /// length in bits as a 64-bit big-endian integer, which completes the last block.
    pub fn finalize(mut self) -> [u8; 32] {
        let bit_len = self.len * 8;
        self.update(&[0x80]);
        while self.len % 64 != 56 {
            self.update(&[0]);
        }
        self.update(&bit_len.to_be_bytes());
        let mut digest = [0; 32];
        for (bytes, word) in digest.chunks_exact_mut(4).zip(self.state) {
            bytes.copy_from_slice(&word.to_be_bytes());
        }
        digest
    }
}

impl Default for Sha256 {
    fn default() -> Sha256 {
        Sha256::new()
    }
}

/// The sum of xs mod 2³². The dev profile checks for overflow, so SHA-256's additions must wrap
/// explicitly.
fn wrapping_sum(xs: &[u32]) -> u32 {
    xs.iter().fold(0, |s, &x| s.wrapping_add(x))
}

/// The compression function (§6.2.2), which folds one 64-byte block into the hash value. All
/// additions are mod 2³².
fn compress(state: &mut [u32; 8], block: &[u8; 64]) {
    // 1. The message schedule: the block as 16 big-endian words, then
    //    W_t = σ₁(W_{t−2}) + W_{t−7} + σ₀(W_{t−15}) + W_{t−16}, with σ₀, σ₁ from §4.1.2.
    let mut w = [0u32; 64];
    for (w_t, bytes) in w.iter_mut().zip(block.chunks_exact(4)) {
        *w_t = u32::from_be_bytes(bytes.try_into().unwrap());
    }
    for t in 16..64 {
        let (x, y) = (w[t - 15], w[t - 2]);
        let s0 = x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3); // σ₀
        let s1 = y.rotate_right(17) ^ y.rotate_right(19) ^ (y >> 10); // σ₁
        w[t] = wrapping_sum(&[s1, w[t - 7], s0, w[t - 16]]);
    }
    // 2. The working variables a, …, h start at H⁽ⁱ⁻¹⁾.
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    // 3. The 64 rounds, with Σ₀, Σ₁, Ch and Maj from §4.1.2.
    for (k_t, w_t) in K.into_iter().zip(w) {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25); // Σ₁(e)
        let ch = (e & f) ^ (!e & g);
        let t1 = wrapping_sum(&[h, s1, ch, k_t, w_t]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22); // Σ₀(a)
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        (h, g, f, e, d, c, b, a) = (g, f, e, d.wrapping_add(t1), c, b, a, t1.wrapping_add(t2));
    }
    // 4. H⁽ⁱ⁾ = H⁽ⁱ⁻¹⁾ + (a, …, h), word by word.
    for (h_j, v) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
        *h_j = h_j.wrapping_add(v);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(digest: [u8; 32]) -> String {
        digest.iter().map(|b| format!("{b:02x}")).collect()
    }

    #[test]
    fn nist_vectors() {
        // NIST's example digests, each confirmed with `shasum -a 256`. The 448-bit message leaves
        // no room in its block for 0x80 and the length, so its padding spills into a second
        // block; the other three pad within one block.
        let million_a = vec![b'a'; 1_000_000];
        let vectors: [(&[u8], &str); 4] = [
            (
                b"",
                "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            ),
            (
                b"abc",
                "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
            ),
            (
                b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
                "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
            ),
            (
                &million_a,
                "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0",
            ),
        ];
        for (message, digest) in vectors {
            assert_eq!(hex(sha256(message)), digest);
        }
    }

    #[test]
    fn uneven_updates_match_one_shot() {
        // Chunks of 1, 63, 64 and 65 bytes, in turn, start and end at every offset in a block.
        let data = vec![b'a'; 1_000_000];
        let mut hasher = Sha256::new();
        let (mut rest, mut sizes) = (&data[..], [1, 63, 64, 65].into_iter().cycle());
        while !rest.is_empty() {
            let (chunk, tail) = rest.split_at(rest.len().min(sizes.next().unwrap()));
            hasher.update(chunk);
            rest = tail;
        }
        assert_eq!(hasher.finalize(), sha256(&data));
    }
}
