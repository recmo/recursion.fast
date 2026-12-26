# Fourteen-column placement and multilinear evaluation

The Lean modules in this directory use the namespace `Packed674.Columns14`.
They are standalone proofs against the final submission library. The running
submission still uses its original placement and folding schedule.

## Address map

[ColumnPages.lean](../lean/ColumnPages.lean) gives the input type `Pages`. Its 169
ranked pages contain 8,192 low-subfield limbs each. `pageStack` embeds them
into the logical 21-bit stack using the existing `SparsePages.rank`.
For arbitrary stacks, the corresponding hypotheses are zero outside the
live pages and membership of each limb in the 32-bit subfield.

[ColumnTiles.lean](../lean/ColumnTiles.lean) gives the complete table of 18 aligned
blocks. Each tile holds 1,024 limbs or 256 four-limb coefficients. A block
with fields `bits, src, dst` takes the tile interval starting at
`src * 2^bits` of length `2^bits` to the same-sized interval starting at
`dst * 2^bits`, preserving all lower address bits. `valid_all` checks both
directions, exact support, and uniqueness of destination hits on the
2,048 tile indices using kernel reduction. [ColumnPlacement.lean](../lean/ColumnPlacement.lean)
lifts that check to every limb, including dot-product preservation.

The polynomial index is `16 * row + lane`. The bridge uses the following
order of physical bits, least significant first. Slices exclude the upper
endpoint.

| Physical bits | Source coordinate |
|---|---|
| 0–1 | limb |
| 2–9 | row[0:8] |
| 10 | lane[0] |
| 11–15 | row[8:13] |
| 16–17 | lane[1:3] |
| 18–19 | row[13:15] |
| 20 | lane[3] |

[ColumnPacking.lean](../lean/ColumnPacking.lean) defines `layout` as an equivalence
and uses the existing tower packer with its address rotation cancelled.
`compact` returns 14 columns of 24,832 coefficients. `extend` inserts zeros
back into the logical cube. `coefficient_zero` proves that lanes 14 and 15
are zero, all rows from 24,832 onward are zero, and lanes 8–13 also vanish
in rows 24,576–24,831. This leaves 1,536 padding coefficients (24 KiB) in
the rectangle. The 346,112 remaining slots preserve the complete ranked
pages, including any slack inside them.

`pages_roundtrip` and `pages_injective` prove lossless encoding.
`compact_holds` preserves honest claims. In the other direction,
`recovered_holds` interprets any rectangle as a supported stack. Unused
slots have zero weight, so this implication needs no honest-padding
assumption. It does not enforce a low-degree test on a prover.

## Evaluator

[ColumnMask.lean](../lean/ColumnMask.lean) computes the less-than and equality
states of a binary comparator in one traversal. `support_mle` proves its
combined lane and row mask at every field point, and `occupied_iff`
connects the mask to the physical addresses. The first eight lanes use
the full 24,832 rows. Six lanes use 24,576 rows.

[ColumnMLE.lean](../lean/ColumnMLE.lean) evaluates each aligned block by freezing
the original high coordinates to its source and multiplying by an
equality selector on its destination. The free low bits and the selector
use disjoint coordinates. This proves multiaffinity even off the Boolean
cube. Multiplying an arbitrary claim MLE by a mask at the challenge point
would generally lose that property.

[ColumnClaim.lean](../lean/ColumnClaim.lean) implements the transformation on
`FClaim` over `FE2`. Each evaluation uses 18 source-function calls and
18 high-bit equality products, independent of the number of limbs in a
tile. This is a fixed-layout count. It gives no timing guarantee for the
source-function calls.

[ColumnPoint.lean](../lean/ColumnPoint.lean) proves that permuting the challenges
gives the correct interpolation in interleaved polynomial order.
[ColumnPackedMLE.lean](../lean/ColumnPackedMLE.lean) proves that if an evaluator
for the original limb MLE is supplied, one reindexed evaluation at the
two normalized tower coordinates, scaled by (1 + g)(1 + Y), gives the
packed coefficient MLE. The verifier can use the separate weight
transformation without access to the private witness.

## Replay

From this worktree root with the shared final submission build available,
run the following command.

```sh
RS_BASE="$(realpath ../../.lake/lean-audit/out)" \
RS_LAKE_ROOT="$(realpath ../..)" \
nix develop --command bash submissions/final/rs-guess/verify_placement.sh
```

The script generates fresh module outputs and checks one module at a
time. The final axiom reports should contain only `propext`,
`Classical.choice`, and `Quot.sound`. The [RS list bound](Columns.md)
is independent. [Opening14.md](Opening14.md) covers the shortened folds,
the native terminal driver and the Lean verifier and extractor checks.
