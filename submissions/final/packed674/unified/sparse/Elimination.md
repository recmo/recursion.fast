# Typed linear elimination on #1053

This is an offline experiment on the development branch. It changes the
terminal matrix, logical-to-physical mapping and wire format together.
The accepted release on master is unchanged. The new proof does not run
under the #1053 badge.

## What changed

[eliminate.py](eliminate.py) uses the [stack census](StackBudget.md) to
choose 54,991 non-bit cells with at most two matrix references. Each is
zero or an XOR of one or two retained inputs. None depends on another
removed cell. The generator substitutes these expressions into the two
multiplicands separately and combines terms on the additive side of
linear equations. Selectors 2 and 3 have the same weight in this sumcheck.

The reduced matrix has 1,988,475 terms, down from 2,104,722 (−5.52%).
Dense renumbering packs 245,799 remaining typed words into 61 pages.
With the existing six Keccak checkpoints this reduces the occupied
footprint from 192 to 169 pages. The alternative placement preserves the
low 11 bits of each typed address in 68 pages. Both fit in 176 pages.
The physical permutation distributes the spare pages across the columns,
so each first-layer row ends with 80 known zero bytes instead of 64.
The nonce and path transport reuses these bytes. Neither variant reduces
the 21-bit stack dimension.

[eliminate_equiv.rs](eliminate_equiv.rs) checks all 1,048,576 row indices
symbolically. It checks each omitted cell against one coordinate of an
original additive equation. After substitution the two multiplicands and
the sum of the two additive columns must match the new matrix coefficient
by coefficient. It also checks that the retained mapping is injective and
the right-hand sides use retained inputs. Both layouts passed. Flipping
one coefficient bit in the reduced matrix failed at row 3. This check is
a development test, not a Lean certificate.

## Proof measurements

The offline prover uses the signed intermediate from the five-step
checkpoint fixture and a local outer oracle keyed by 32 copies of byte 7.
All variants solve the same original witness, validate the original
equations and preserve the statement. The reduced runs reconstruct and
compare the entire logical witness, check every reduced constraint,
run both sumchecks and open the new commitment. The native reader checks
the opening, wire round trip and oracle answers. The front checker
matches the first 211 queries. These are unsigned terminal proofs.

| Layout | Fixed bytes | Sibling bytes | Proof bytes | Queries |
|---|---:|---:|---:|---:|
| Original | 19,520 | 20,568 | 40,088 | 1,115 |
| Dense | 19,248 | 20,661 | 39,909 | 1,118 |
| Low 11 bits preserved | 19,248 | 20,755 | 40,003 | 1,121 |

Both layouts save exactly 17 × 16 = 272 fixed bytes. Changing the
commitment changes all subsequent challenges. On this fixture the dense
proof saved 179 bytes and the aligned proof saved 85. Under the existing
first-eligible model, unchanged draw counts and domains imply a mean of
39,862.21 bytes versus 40,134.21. This is a distributional estimate.

## Verification measurements

[measure-matrix.c](measure-matrix.c) calls the compiled Lean
Matrix.Cache.direct export. It initializes the original live cache and
rebuilds four diagnostic caches with the same build, locality and product
bank functions. It rotates the order each iteration on CPU 0. Each result
must agree with Cache.oneLookup and the [independent Rust evaluation](eliminate_check.rs).
The two trace points are taken from the original and dense proofs above.
The original-index variant is a matrix-only diagnostic. It keeps logical
addresses intact to isolate the effect of renumbering.

| Matrix | Original point, ms | Dense point, ms |
|---|---:|---:|
| Original live cache | 4.310 | 4.028 |
| Rebuilt original | 4.253 | 3.953 |
| Dense | 4.898 | 4.564 |
| Reduced with original indices | 4.617 | 4.243 |
| Low 11 bits preserved | 6.408 | 5.947 |

These are median elapsed times after the first call, 30 samples per
layout per point. The dense reduction slowed the matrix call by 0.54–0.59 ms
relative to the live cache. Term count is a poor proxy for the cost of the
grouped evaluator. Preserving just the low bits made the regression larger.
No full signed verifier time is available. The gate's original check ties
the cache to the original typed program. Shipping this would require a
Lean transformation theorem, checked placement, updated column weights,
wire decoding, extractor reconstruction and new certification. The
benchmark excludes initialization and cannot establish the 64 ms cap.

## Reproduce

From the repository root with the archived local #1053 build and fixture,
use a new output directory. The script runs only the terminal stage.
It never edits the badge or reads a secret from the original run.

    w=.lake/674work/unified
    sp=submissions/final/packed674/unified/sparse
    nix develop --command bash "$sp/eliminate_run.sh" "$w/elim-new" \
      "$w/compact42/native-v4/asm-accelerated/src/terminal" \
      "$w/signed5/proof-5.bin" "$w/compact40/development/driver" 0

Signed intermediate SHA-256
1ec881f42fc6465bd964e11bf7676b6884bccb4dc083ac69d0945dc16eb54094.
Development RFBadgeVerify.o SHA-256
bd5d7f7e3f8b1457d062c28420511de55efa780913b4ae97c6fad8205d7d1f7f.

## Repeatability

A clean rebuild reproduced all three logical proofs, transported proofs
and traces byte for byte. The second benchmark run measured 6.801 vs
7.636 ms at the original point and 7.014 vs 7.896 ms at the dense point.
Absolute times varied considerably between runs. Across the four paired
medians the dense variant took 12.3–13.6% longer. The [raw elapsed
samples](elimination-times.csv) include iteration zero, which is excluded
from the medians above. This is local offline repeatability. It does not
test the runner's secure service.
