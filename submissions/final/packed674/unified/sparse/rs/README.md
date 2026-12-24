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
