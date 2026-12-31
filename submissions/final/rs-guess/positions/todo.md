# Private WHIR witness reduction and public-position verification

Keep changes in `submissions/final/` independent of ARS and PRS. The [matched AVX2 run](Release76.md) recorded 34,087 proof bytes for public 14/11/9 and 35,830 for the private control. Both replayed successfully. Only the private control passed local certification. Use the same master revision, rates, query counts and search budget within each comparison.

## Public 14/11/9 certificate

- [x] Prove terminal and intermediate extraction, the guard checks, the joint error bound and perfect completeness for arbitrary accepted signed children.
- [x] Connect the [concrete submission](Solution76.lean.in) to the refitted price and the 1,045,343-statement extractor. Check the theorem's axiom closure and the uncombined organiser Gate.
- [x] Fit the grouped sources within the Lean file and byte caps and verify the four decoded setup strings.
- [x] Compile all 1,024 grouped Lean sources and verify the grouped declaration and axiom closure. Pass the organiser Gate and AVX2 package quick check.
- [ ] Run clean certification of the combined files and the full signed stream with the revised initialization and first-layer hash. Measure startup and verification with that badge.

## Implementation prompt for reducing private WHIR witness storage

Starting from the [14/11/9 public-position prototype](Recovered.md), reduce the 144-page terminal witness toward 128 pages. Keep the 7/6 intermediate schedule, final rates and query counts fixed for comparison. Keep the opened rows, Merkle paths and additional challenges private. Preserve 128-bit knowledge soundness and the general fallback for arbitrary accepted signed children. Benchmark each change independently before combining them.

### 1. Prune unused computations and share repeated expressions

- [ ] Reproduce the baseline from [Matrix.lean](Matrix.lean) and the saved raw matrix and retention map. Count the 52 weight evaluations separately from the Horner chain and the 51 opening folds.
- [ ] Walk dependencies backward from every observable output and required constraint. Preserve assertions, transcript bindings, selector checks and externally referenced cells. Remove only unused computations whose outputs can be reconstructed.
- [ ] In [cmTabG](../../lean/PackedBundle0237Part1.lean#L889), propagate demand for entry zero backward through the 72-entry tables. In [regionG](../../lean/Lvm6VPhiCons.lean#L1037), share repeated equality products across regions and copies.
- [ ] Merge identical expressions before compression. Compare symbolic operands, coefficients and selectors across all public positions. Avoid merging expressions that happen to agree on a fixture. Rebuild the sparse template, address maps, inverse maps and packed layout.
- [ ] Prove projection and reconstruction in Lean. Check the original and reduced constraints on signed children, degenerate positions and mutations. Rerun all compression passes and measure actual page allocation.

The preliminary dependency analysis used the existing retention map. The last column estimates how many retained words would still be needed. It has not been measured on a regenerated matrix.

| Weight arithmetic | Current retained words | Estimated after pruning and sharing |
|---|---:|---:|
| Two ring weights | 13,560 | 12,968 |
| Carry table in cmTabG | 8,936 | 3,242 |
| Keccak region mapping | 5,346 | 760 |
| Other weights | 1,142 | 766 |
| Total excluding Horner | 28,984 | 17,736 |

The estimated reduction is 11,248 words, or 2.75 pages of capacity before repacking. Count each saving once.

### 2. Specialize ring-weight arithmetic

- [ ] Profile [ringWeightGen and wG](../../lean/PackedBundle0205.lean#L1177). Separate coefficient generation, repeated squaring, equality products and accumulation. Remove unused final squarings and share common factors where valid.
- [ ] Compare a direct circuit with a structured sumcheck for the two ring weights. Investigate reuse of the terminal Frobenius machinery. Prove the required identities over the actual field and account for any additional linear maps or openings.

### 3. Test batching into the existing sponge GKR

- [ ] Use the [shared typed sumchecks](../../README.md#L143) and [GKR rider security argument](../../lean/LvmGrandProductSecurity.lean#L94) as a starting point. Prototype the 31 first-level and 20 second-level row folds, then the ring-weight product trees. The folds currently retain 6,510 and 2,520 words respectively.
- [ ] Draw the layer and challenge schedule. For each proposed join, check that claims are fixed before sampling the batching challenge, round degrees fit and the terminal input claims bind to committed rows and signed challenges. Identify every residual claim and price its opening.
- [ ] Keep internal layer values in prover memory where possible. Measure committed boundary values, added proof elements, oracle calls and verifier work. Compare shared rounds with the pruned direct circuit. Keep protocol changes isolated until their soundness and cost are established.

### 4. Validate and decide

- [ ] Compare master, unchanged 14/11/9, pruning and sharing, specialized ring weights, and each GKR variant on matched streams using AVX2. Check keyless replay and acceptance. Report typed words, trace storage, Keccak state, padding, allocated pages, proof bytes, prover time, verifier time and time × bytes.
- [ ] Account for transcript consistency, dynamic coefficients, knowledge error, qV and extractor fuel. Check the 64 ms verifier cap with the compiled badge. Label Yukon projections separately from measurements.
- [ ] Report the remaining gap to 128 pages after repacking. The arithmetic opportunities alone do not account for the full 16-page gap. Verify any proposed fold reduction at fixed rate and query counts in an end-to-end run.
