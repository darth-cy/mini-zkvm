//! Merkle trees over the rows of a matrix: row i of an L-row matrix is leaf i, so one opening
//! reveals every column at one point, as needed for a row of an LDE. With H = SHA-256:
//! - leaf = H(0x00 ‖ row), each element written as its canonical value (`Fp::to_u32`) in 4
//!   little-endian bytes, so a row of width w is 4w bytes;
//! - node = H(0x01 ‖ left ‖ right), where left and right are its children's 32-byte hashes.
//!
//! L is the matrix height and must be a power of two. For L = 1 the root is the leaf hash.

use crate::hash::Sha256;
use field::Fp;
use poly::Matrix;

/// The prover's side of a commitment. It keeps a clone of the committed matrix so that `open`
/// can return rows.
pub struct MerkleTree {
    rows: Matrix,
    /// A 1-based heap: `nodes[1]` is the root, `nodes[L + i]` is leaf i,
    /// `nodes[j] = H(0x01 ‖ nodes[2j] ‖ nodes[2j + 1])` for 1 ≤ j < L, and `nodes[0]` is unused.
    nodes: Vec<[u8; 32]>,
}

/// Commits to the rows of m, whose height must be a power of two: the root, and the tree that
/// opens it.
pub fn commit(m: &Matrix) -> ([u8; 32], MerkleTree) {
    let n = m.height();
    assert!(n.is_power_of_two());
    // The leaves go in nodes[n..2n]; the inner nodes are then filled in from nodes[n − 1] down
    // to nodes[1], so each one's children are ready before it.
    let mut nodes = vec![[0; 32]; n];
    nodes.extend((0..n).map(|i| leaf_hash(m.row(i))));
    for j in (1..n).rev() {
        nodes[j] = node_hash(&nodes[2 * j], &nodes[2 * j + 1]);
    }
    let tree = MerkleTree {
        rows: m.clone(),
        nodes,
    };
    (tree.nodes[1], tree)
}

impl MerkleTree {
    /// The opening of leaf `index`: its row, and the log₂ L sibling hashes on its path to the
    /// root, from the bottom up.
    pub fn open(&self, index: usize) -> (Vec<Fp>, Vec<[u8; 32]>) {
        let n = self.rows.height();
        assert!(index < n);
        let (mut path, mut j) = (Vec::new(), n + index);
        while j > 1 {
            path.push(self.nodes[j ^ 1]);
            j /= 2;
        }
        (self.rows.row(index).to_vec(), path)
    }
}

/// Whether (row, path) opens leaf `index` of a `leaves`-leaf tree under `root`. The leaf count
/// must come from the verifier, never from the opening. Under an untrusted depth, a prover can
/// build an unbalanced tree in which one index opens to different rows at different depths, and
/// the 0x00/0x01 prefixes do not prevent it. So it requires index < leaves and exactly
/// log₂ leaves siblings. It then hashes the leaf and folds in the path from the bottom up: at
/// each level the index's low bit says whether the running hash is the left (0) or the right (1)
/// child, and the index shifts right.
pub fn verify(
    root: &[u8; 32],
    leaves: usize,
    mut index: usize,
    row: &[Fp],
    path: &[[u8; 32]],
) -> bool {
    assert!(leaves.is_power_of_two());
    if index >= leaves || path.len() != leaves.trailing_zeros() as usize {
        return false;
    }
    let mut hash = leaf_hash(row);
    for sibling in path {
        hash = if index & 1 == 0 {
            node_hash(&hash, sibling)
        } else {
            node_hash(sibling, &hash)
        };
        index >>= 1;
    }
    hash == *root
}

/// H(0x00 ‖ row), each element as the 4 little-endian bytes of its canonical value.
fn leaf_hash(row: &[Fp]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update(&[0x00]);
    for x in row {
        hasher.update(&x.to_u32().to_le_bytes());
    }
    hasher.finalize()
}

/// H(0x01 ‖ left ‖ right).
fn node_hash(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update(&[0x01]);
    hasher.update(left);
    hasher.update(right);
    hasher.finalize()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::sha256;
    use field::P;

    // xorshift64
    struct Rng(u64);

    impl Rng {
        fn u32(&mut self) -> u32 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 as u32
        }
    }

    const N: usize = 1 << 12;

    /// A random N × 4 matrix, its root and its tree.
    fn random_tree(rng: &mut Rng) -> (Matrix, [u8; 32], MerkleTree) {
        let m = Matrix::new(4, (0..4 * N).map(|_| Fp::from_u32(rng.u32())).collect());
        let (root, tree) = commit(&m);
        (m, root, tree)
    }

    #[test]
    fn honest_openings_verify() {
        let (m, root, tree) = random_tree(&mut Rng(1));
        for i in 0..N {
            let (row, path) = tree.open(i);
            assert_eq!(row, m.row(i));
            assert_eq!(path.len(), 12);
            assert!(verify(&root, N, i, &row, &path));
        }
    }

    #[test]
    fn tampered_openings_fail() {
        let mut rng = Rng(2);
        let (_, root, tree) = random_tree(&mut rng);
        for _ in 0..8 {
            let i = rng.u32() as usize % N;
            let (row, path) = tree.open(i);
            for c in 0..4 {
                let mut bad = row.clone();
                bad[c] = bad[c] + Fp::ONE;
                assert!(!verify(&root, N, i, &bad, &path));
            }
            for level in 0..path.len() {
                let mut bad = path.clone();
                bad[level][rng.u32() as usize % 32] ^= 1;
                assert!(!verify(&root, N, i, &row, &bad));
            }
            assert!(!verify(&root, N, i ^ 1, &row, &path));
            assert!(!verify(&root, N, i + N, &row, &path));
        }
    }

    #[test]
    fn the_leaf_count_pins_the_depth() {
        // An unbalanced tree, root = H(0x01 ‖ h ‖ leaf(x)) with h = H(0x01 ‖ s ‖ leaf(y)): index 1
        // opens to x at depth 1 and to y at depth 2. Each opening verifies only under its own
        // leaf count, so a trusted count makes the opening binding.
        let (x, y, s) = ([Fp::from_u32(1)], [Fp::from_u32(2)], [3; 32]);
        let h = node_hash(&s, &leaf_hash(&y));
        let root = node_hash(&h, &leaf_hash(&x));
        let (path_x, path_y) = ([h], [s, leaf_hash(&x)]);
        assert!(verify(&root, 2, 1, &x, &path_x));
        assert!(!verify(&root, 2, 1, &y, &path_y));
        assert!(verify(&root, 4, 1, &y, &path_y));
        assert!(!verify(&root, 4, 1, &x, &path_x));
    }

    #[test]
    fn hashes_follow_the_documented_encoding() {
        // One row: the root is the leaf H(0x00 ‖ 1 ‖ p − 1), opened by an empty path.
        let m = Matrix::new(2, vec![Fp::from_u32(1), Fp::from_u32(P - 1)]);
        let (root, tree) = commit(&m);
        assert_eq!(root, sha256(&[0, 1, 0, 0, 0, 0, 0, 0, 0x78]));
        let (row, path) = tree.open(0);
        assert!(path.is_empty() && verify(&root, 1, 0, &row, &path));
        // Two rows: the root is H(0x01 ‖ leaf 0 ‖ leaf 1).
        let m = Matrix::new(1, vec![Fp::from_u32(1), Fp::from_u32(2)]);
        let (leaf0, leaf1) = (sha256(&[0, 1, 0, 0, 0]), sha256(&[0, 2, 0, 0, 0]));
        assert_eq!(commit(&m).0, sha256(&[&[1][..], &leaf0, &leaf1].concat()));
    }
}
