# First-layer list bound

Run `python3 -B sparse/rs/stage.py DIR/lean` after the 17/11/9 layer
parameters and the original band tables have been staged. The command
installs the four Lean files in this directory and rewrites the marked-family
bridge in `PackedBundle0320` and the imports' coverage obligations in
`PackedBands`. The draw threshold, opening allowance and native verifier
parameters are separate schedule edits.

The argument adapts the 132,000-agreement profile of the local
`submissions/final/rs-guess` development. `RSGuess` reuses the rank
process through `PackedMixture`. `RSOccupancy` bounds the expected
score for guessing a pair of labels, including the penalty for exactly
three matches. `RSDual` combines the pair score with the original star
score. The new modules depend only on the submission's own library.
They have no dependency on `Solution` or a separately built certificate.

The first layer has 2²³ coordinates, tuple degree at most 32,773,
list cap 2⁶⁵, pruning power 7, initial width 2,082,790 and 138,682
retained labels. Its clipping allowance is 49,118 / 1,000,000. The
staged `MarkedFamily.witnessed` checks the same pruning inequalities
for all three layers. The first layer uses `Guess.count_witnesses`
to bound the bad-domain probability by 2⁻²⁵⁶. The other layers keep
the original count proof and their existing parameters.

## Numerical certificate

`PackedBandLayer0.lean` is the complete, reproducible certificate data.
It keeps 29 distinct source trials. The initial weights were retuned by
maximizing the sampled interval slack, then minimizing the estimated
cell count by damped Newton steps. The search also tried dropping one
trial and sharing a trial set across adjacent intervals. Dynamic
programming selected the cheapest complete cover after integer rounding.
The resulting 57 bands contain 88 weighted terms.

At each cell, `Entry.value` uses the pair estimate unless the cell lies
in the prefix and its left endpoint reaches the trial's `starStart`.
`Entry.value_le` proves that either selection is bounded by the maximum.
The crossover is an optimization hint with no required correctness
assumption. The grid evaluates 2,703 star and 5,244 pair estimates,
down from 13,322 evaluations of each. Each band has its own kernel
check. The final theorem checks the complete interval cover and combines
the checks into `Guess.B65.certifiedCover`. No optimizer or floating
point result is trusted by Lean.

## Optional replay optimization

Run `python3 -B sparse/rs/by_band.py DIR/lean` after staging the two
other grids. It keeps every cell, fee, inequality and endpoint in layers
1 and 2. The only change is the decomposition of each `rows.all`
certificate into private per-band checks and a short conjunction proof.
This reduces the amount of arithmetic normalized in a single kernel call.

## Feasibility of 130,000 agreements

The estimates below refer to the earlier grid. The [updated width proof](../rs130/README.md) supersedes this estimate and includes isolated replay measurements.

The width-sensitive profile in the separate `rs-guess` development is an
experimental alternative. The staging pass here still installs 132,000.
The smaller agreement count keeps the same domain, degree and 65-bit
list bound. It changes how the marked-family proof obtains a witness.

For layer 0, apply `width_witness_of_marks` directly to
`MarkedFamily.shared` before using the single-cover pruning argument.
Select one sublist and one prefix before choosing a regime. Restrict
the existing `MarkedFamily.witnessed` proof to layers 1 and 2, since
its fixed retention and clipping guarantees need not hold for the new
first layer. The width argument uses the potential
`w^5 × max(w, 3 × 32774)^5` and an initial width bound of 2,114,833.

| Prefix width cap | Retained | Clipping allowance | Original bands | Retuned bands | Star checks | Pair checks |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 65,548 | 7,162 | 0.081951 | 1 | 1 | 161 | 175 |
| 114,709 | 229,213 | 0.081951 | 8 | 4 | 797 | 1,129 |
| 8,388,608 | 8,131,372 | 0.038773 | 50 | 49 | 2,248 | 4,084 |

Import the width selection and witness lemmas through the local
`PackedRS` and `PackedMixture` library. Use the width-aware dual, which
adds a nonnegative prefix coefficient to each prefix cell and charges
that coefficient times the width cap in the budget. Retain the checked
per-cell score selection and per-band proofs. Charge 2⁻²⁶⁴ per band,
including that price in the trial costs. Each regime has at most 64
bands, giving 2⁻²⁵⁸ per regime. Take the union of the three events to
obtain the required 2⁻²⁵⁶ bound even when the events overlap. Update the
opening allowance and recheck the draw threshold in both Lean and the
native schedule.

The original 59 bands require 16,583 evaluations of each score. An
offline search using the same trial pool, adjustable prefix charges
and adjacent-interval merging reduced this to 8,594 selected checks.
An integer check confirmed the interval coverage, grid inequalities
and budgets for the retuned rows. No Lean certificate or timing was
produced for this alternative. Scaling from the 23.07 CPU seconds
measured for the 132,000 grid alone suggests about 1.4–2 additional
seconds for the new grid. With the new proof obligations, a provisional
3–7 second total increase would leave little room in a ten-second
replay margin. The estimated 24-byte gain requires a separate timed
and secure replay before reconsidering the release choice.
