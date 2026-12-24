//! Reduction on the upper logical half, directly on the caller's transcript.
//! Enable keccak_gkr/every to test all 25 output lanes. The p17-only R13
//! reduction zeroes 21 of them and does not implement this verifier.
use crate::shared::Half;
use keccak_gkr::tree::{self, Tree};
use primitives::{
    field::{F64, F128},
    transcript::ProverState,
};
use r3core::claim::PClaim;

pub fn reduce(ps: &mut ProverState, upper: &[F64], root: &[u8; 32]) -> Half {
    assert_eq!(upper.len(), 1 << 21);
    let blocks = (0..1 << 17)
        .map(|i| std::array::from_fn(|m| upper[(m << 18) + (1 << 17) + i].0))
        .collect();
    let tree = Tree::new_fast_outputs(blocks);
    assert_eq!(&tree.root(), root);
    let (witness, stack, fill) = tree.witness_deferred(tree::SLOTS);
    fill.claim_all();
    drop(fill);
    assert_eq!(&stack[..upper.len()], upper);
    assert!(stack[upper.len()..].iter().all(|&x| x == F64::ZERO));
    let out = tree::prove_tree_live(ps, &tree, &witness, &stack, 16);
    assert!(out.outputs.is_none());
    let h = std::array::from_fn(|m| u64::from_le_bytes(root[8 * m..8 * m + 8].try_into().unwrap()));
    let claims = out
        .wiring_claims(&h)
        .into_iter()
        .map(|(mut p, y)| {
            assert_eq!(p.len(), 22);
            assert_eq!(p.pop(), Some(F128::ZERO));
            PClaim::point("tree", 0, p, y)
        })
        .collect();
    let mut point = out.inputs.point;
    assert_eq!(point.len(), 22);
    assert_eq!(point.pop(), Some(F128::ZERO));
    Half {
        point,
        slices: out.inputs.slices,
        claims,
    }
}
