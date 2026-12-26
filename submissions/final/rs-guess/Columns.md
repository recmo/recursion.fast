# Shortened L0 width search

The 14-column layout meets the strict target at 100,068 agreements.
The 13-column search failed there. A separate 13-column run passed at
107,500. Neither result is an optimum. Both use 8,388,608 random 64-bit
coordinates and list cap 2⁶⁵. The degree bound includes the same five
extra degrees as the existing L0 schedule.

| Columns | Low coefficients | Degree | Agreements | Bands | Numerical checks |
|---|---:|---:|---:|---:|---|
| 14 | 24,832 | 24,837 | 100,068 | 176 | Exact Python and Lean |
| 13 | 26,624 | 26,629 | 100,068 | No cover | Six of eight regimes failed |
| 13 | 26,624 | 26,629 | 107,500 | 115 | Exact Python |

At frequency 0.06, fitting the widest regime at 100,068 with the same
62 trials gave sampled costs 105,241.30 for 13 and 99,040.60 for 14.
This is diagnostic only. The optimizer uses a 35-mark margin and a
depth limit of 16. The [failed run](columns13-target.log) reports the
first unresolved interval in each regime. Its cost need not be the peak.

## Width selection

Write k for degree plus one. Recompute the mass bound at the reduced
degree and use the potential

    F(w) = w^5 max(w,3k)^2 max(w,7k)^3 max(w,20k).

The old three-regime potential retained just 523 labels at the first
endpoint. The revised one retains 1,585. With r = ceil(n k / m), the
retained floor at each lower endpoint l is floor((2⁶⁵+1) F(l)/F(r)).

| Maximum width for 14 | Retained | Loss in millionths | Bands |
|---:|---:|---:|---:|
| 34,773 | 1,585 | 81,961 | 1 |
| 49,676 | 8,527 | 81,961 | 1 |
| 64,578 | 50,736 | 81,961 | 1 |
| 91,900 | 188,370 | 81,961 | 8 |
| 149,028 | 1,672,336 | 56,694 | 11 |
| 203,671 | 49,316,264 | 56,694 | 26 |
| 558,855 | 705,932,263 | 38,783 | 64 |
| 8,388,608 | 19,213,876,934,932 | 35,090 | 64 |

For x = v/w ≤ 1, each added factor max(w,b)^a contributes x^a
when v ≥ b. Otherwise it contributes (b/w)^a once w ≥ b.
The checker verifies that the preceding allowance times (b/w)^a at
the new cutoff fits the next allowance. Direct clipping uses powers
4, 6, 9 and 10. The 13-column fallback replaces the final factor with
max(w,40k)^2 and changes the last cutoff to 46k and power to 11.

Each band costs 2⁻²⁶⁴. Sum actual band counts across regimes to get
176 × 2⁻²⁶⁴ < 2⁻²⁵⁶. Applying the old uniform 64-band allowance
eight times would exceed the budget. The standalone Lean proof now covers selection, every numerical band
and the combined probability bound. The production degree, prover,
verifier and certificate are unchanged.

## Lean theorem

[ColumnSelection.lean](ColumnSelection.lean) generalizes the shortest-prefix
argument to any positive width cost and allowance satisfying the clipping
inequality and the one-mark minimum. [ColumnFactor.lean](ColumnFactor.lean)
proves those conditions for the four powers above. [ColumnWitness.lean](ColumnWitness.lean)
chooses one sublist before selecting a regime and checks all eight retained
counts. [ColumnCharges.lean](ColumnCharges.lean) carries each cover's actual
count through the union bound, including overlapping events.

In [ColumnBound.lean](ColumnBound.lean), `Columns14Bound.list_bound_exact`
bounds the fraction of bad words by 176 / 2²⁶⁴. The corollary
`list_bound_100068` gives the required 2⁻²⁵⁶ bound. A bad word has more than
2⁶⁵ distinct tuples of degree at most 24,837 with 100,068 marks each on
a common injective support. The proof uses the maintained submission
definitions of the embedding and tuple overlap. The calculation assumes
the stated degree bound. Enforcing it in a shortened prover is separate.

## Reproduction

Run in this directory inside the Nix development shell. The rs-guess
sources were copied from the original checkout because they were
untracked at c47e450. Fitting also uses NumPy and SciPy. Replay needs
only Python's standard library. The fit writes separate fit-*.json files.

    python3 -B column_check.py
    python3 -B column_fit.py 14 100068
    python3 -B column_fit.py 13 100068
    python3 -B column_fit.py 13 107500
    python3 -B column_grid.py > /tmp/ColumnsGrid.lean

The 13-column target command exits nonzero on incomplete coverage.
For a full replay from the worktree root, point `RS_BASE` at the
compiled final submission library. `RS_LAKE_ROOT` selects a checkout
with the same Lean dependencies and defaults to this worktree.
The following command uses the shared build in the parent checkout.

    RS_BASE="$(realpath ../../.lake/lean-audit/out)" \
    RS_LAKE_ROOT="$(realpath ../..)" \
    nix develop --command bash submissions/final/rs-guess/verify_columns.sh

The script rebuilds the mixture, RS dual dependencies, and marked-family
module from the worktree, then checks the generated grid and proof modules
with one Lean worker. The final axiom report should contain only
`propext`, `Classical.choice`, and `Quot.sound`.

Using the current ticket function unchanged with the 658 + 20 extra
positions and 16 openings gives 267,764,471,396 at 100,068, or 68.892
million expected unbatched trials. The 17-opening baseline takes 68.909
million. This comparison assumes unchanged protocol charges.
