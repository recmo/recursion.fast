# Summing the main score by groups

The [sparse variant](RadiusSparse.md) applies this method to smaller
trees. The counts and source budget comparison below refer to the
original 64,000 and 5,600 mark thresholds.

This is an exact simplification of the [endpoint argument](RadiusChords.md).
It keeps the trials, cuts, frequency cover and agreement thresholds.
The repeated work it removes is the evaluation of every predecessor
count for every trial at every endpoint. It does not remove the need
to prove positivity over frequency.

## 1. Reduce a group to three sums

Fix one end of an affine enclosure and one trial group. The proof
applies separately at each end, even if the maximizing branches differ.
Use zero-based indices for the arrays, so entry i has i+1 predecessors.
For one hit threshold let Lᵢ,Hᵢ be the lower and upper entries for the
tail, and Vᵢ the upper entry for its variance term. Within the group
the center z, the corrections and the clipping parameters are fixed.
Set

    A = z + λ·C⁻,    B = z − ρ·C⁻,
    Rᵢ = max(0, Hᵢ−A, B−Lᵢ).

For a group of length r put

    U = Σ Lᵢ,   V = Σ Vᵢ,   J = 2z Σ Hᵢ − r z² + Σ Rᵢ².

The three possible [clipping sums](RadiusChecks.md#main-rows) are

    a U,
    (U+r a)/2 − (r d + M/d)/4,
    r c + b U − h (J+ηV),

where M = (1−η)J + (η−2a)U + r a² + η(1−η)V. These follow by
distributivity. In particular **sum the squares**. Squaring the mean
radius would have the wrong inequality direction. All clipping parameters
may change at the next group.

The two-hit linear contribution uses the same U. The price of the
one-hit mass Dᵢ is affine in i and nondecreasing. Split once at the
first nonnegative price, taking the upper Dᵢ before it and the lower
afterwards. On each part the price sum is

    Σ (α + βi) Dᵢ = α Σ Dᵢ + β Σ i Dᵢ.

This is why the linear terms can be aggregated even with rounded affine
envelopes, for which the exact binomial telescoping identities need
not hold.

## 2. Sum the squared maximum

For a sequence X define its downward variation on [l,h) by

    D(X) = Σ_{l<i<h} max(0, Xᵢ₋₁−Xᵢ).

For every i in the range,

    X_l − D(X) ≤ Xᵢ ≤ X_{h−1} + D(X).

Sum adjacent differences from l to i and from i to h−1 to prove
the two bounds. This avoids assuming that outward rounding preserves
monotonicity. Write L₋, L₊ and H₋, H₊ for these bounds on the two arrays.

| Sufficient condition throughout a run of length s | Sum of squared radii |
|---|---|
| H₊ ≤ A and L₋ ≥ B | 0 |
| H₋−A ≥ max(0,B−L₋) | Σ Hᵢ² − 2A Σ Hᵢ + s A² |
| B−L₊ ≥ max(0,H₊−A) | Σ Lᵢ² − 2B Σ Lᵢ + s B² |

Each condition proves one branch dominates everywhere on the run.
If none succeeds, add the results for the two halves. At a singleton
the bounds are exact and some branch wins, including ties. This is
induction on length with no assumption about the number of switches.

For each endpoint precompute prefix sums of L, H, L², H², V and the
two downward variations for each threshold, plus four for the two
versions of D and iD. Every sum above then takes one subtraction.
For variation subtract the prefix ending **after** the first element
to exclude the incoming difference. The tables depend only on the
layer and frequency interval, so they can be reused across leaves.
Only the corrections, branch comparisons and final arithmetic are
specific to the group.

## 3. Integer comparison

Use the same rounded inputs and corrections as the original checker.
Expand the squares exactly in integer units before dividing by the
scale. Round the sum once at each required division. For real xᵢ,

    floor(Σ xᵢ) ≥ Σ floor(xᵢ),   ceil(Σ xᵢ) ≤ Σ ceil(xᵢ).

Hence the grouped upper J is no larger than the sum of the old upper
entries. The same holds for M, rounding its positive terms up and
the subtracted term down. Each final lower clipping sum is at least
the old sum. The linear price calculation is exact. The nonnegative
clipping prices and trial weights preserve these comparisons. Thus
**every previously successful interval still works**, independently
of how often the recursion splits. No extra probability budget is used.

The [prefix checker](radius_groups.hpp) implements these identities.
From this directory run

    python radius_slots.py --core --check-groups
    python radius_slots.py --rungs --check-groups

This mode uses the original endpoint sums for acceptance and asserts
equality of both linear calculations and dominance for both clipping
sums in every group visited. It counts only successful intervals in
the final workload totals. Use `--groups` in place of `--check-groups`
to evaluate only the grouped version, which may accept coarser cells.
Neither mode changes L2 or the auxiliary row proofs.

## 4. Lean comparison

There are two baselines. The affine proof is a paper design. The
submission in this checkout uses a different, already formalized
[finite dual](../lean/RS130Dual.lean). Neither the group checker nor
the affine proof has been timed in Lean.

### Against the current Lean certificate

For each definition of a band in [L0](../lean/PackedBandLayer0.lean)
and [L1](../lean/PackedBandLayer1.lean), count the two endpoint lists
together and multiply their combined length by the number of entries
in the test list. This follows `RawBand.check`, `cellGrid` and
`scoreSum` and includes all three L0 width cases.

| Layer | Bands | Trial entries | Cells | Calls to Entry.value |
|---|---:|---:|---:|---:|
| L0 | 54 | 89 | 4,655 | 8,594 |
| L1 | 63 | 161 | 8,427 | 23,973 |
| Total | 117 | 250 | 13,082 | 32,567 |

The existing proof uses a closed formula for a whole trial, with
natural-number powers up to grid^407 and grid^1888 on the two layers.
These have up to 12,211 and 56,641 bits because grid = 2³⁰. The new
checker uses smaller integers but many more operations, including
signed divisions and prefix lookups. A group and an Entry.value
have very different costs. Their count ratio is not a time estimate.

The existing [dual](../lean/RS130Dual.lean), [occupancy](../lean/RS130Occupancy.lean)
and [guess](../lean/RS130Guess.lean) modules total 1,012 lines.
They build on [PackedRS](../lean/PackedRS.lean) and
[PackedMixture](../lean/PackedMixture.lean), another 2,610 lines.
These are size references, not a claim that every line must be replaced.

For planning, I would allow the following ranges in handwritten Lean,
excluding generated witnesses and assuming reuse of the field, finite
probability, and rank infrastructure. These are engineering estimates
based on the modules above, not extrapolated timings.

| New work | Estimated lines |
|---|---:|
| Sequential exposure, basis extension, shortening, collision accounting | 2,000–4,000 |
| Maximizer, indicator moment, conditional variance, clipping | 1,500–3,000 |
| Auxiliary ladder, cuts, affine bounds, signed rounding and checker soundness | 2,000–4,000 |
| Additional prefix sums, variation, branch partition and group arithmetic | 400–900 |
| Total for L0/L1 | 5,900–11,900 |

The last row of work can be proved independently of the probabilistic
argument. Prove a range sum equals a difference of prefixes, then
the variation inequality by telescoping. Prove the three square
identities by ring normalization and combine ranges by induction.
For the final checker prove the rounded grouped expression bounds
the real expression directly. Dominance over the old rounded code
is useful for testing and need not be formalized. This budget excludes
L2, end-to-end parameter integration and a custom witness codec.

### Against the affine paper proof

The following counts are measured by the two comparison replays in §3.
They cover all 81,291 accepted intervals and both ends of each. Each
slot and group handles two thresholds. A run counts one threshold.
Chord-only terms need no radius calculation.

| Layer | Old slots | Groups | Final radius runs | Internal splits |
|---|---:|---:|---:|---:|
| L0 | 324,649,046 | 50,980,104 | 104,262,587 | 2,321,495 |
| L1 | 663,624,452 | 43,431,174 | 88,755,749 | 1,916,795 |
| Total | 988,273,498 | 94,411,278 | 193,018,336 | 4,238,290 |

The repeated slot count falls by a factor of 10.47. The remaining
94.4 million groups are about 2,899 times the number of whole-trial
calls in the current Lean L0/L1 proof. This comparison excludes the
new auxiliary certificates. Even the ideal shared prefix construction
has substantial work. At full table length, two ends for 573 L0 and
821 L1 intervals give 2(573·2200 + 821·6250) = 12,783,700 predecessor
positions, with 18 prefix fields apiece. The table construction should
be shared per interval and discarded after processing its leaves.
Rebuilding it for each leaf would largely defeat the purpose.

With the grouped sums driving acceptance, the same bisection uses
49,332 intervals on L0 and 31,953 on L1. The tighter rounding removes
only six intervals in total. The distinct counts stay at 573 and 821.
This second replay reused the checked auxiliary row outputs. The two
comparison replays above recomputed the auxiliary rows in full.

### Source budget and decision

The [season](../../../harness/season.toml) allows 33,554,432 bytes
under lean/. At this checkout the 479 files use 23,033,414 bytes,
leaving 10,521,018. The existing L0 and L1 band modules occupy
197,314 bytes together. The two main paper trees alone occupy
64,652,629 bytes as JSON lines or 19,444,808 bytes as the supplied
gzip files. Their group definitions were already shared over consecutive
slots, so this arithmetic optimization saves no witness bytes. Even
the gzip size exceeds the available space before decoding logic or
Lean source encoding. A different encoding or replacement of other
modules may change the budget. The gzip sizes are not lower bounds.

I would keep the present Lean certificate. Before porting the new proof,
reduce the number of distinct trials and corrections, then measure one
representative band with kernel reduction and count the encoded witness
bytes. A timing estimate in seconds needs that measurement. Grouping
alone leaves both the certificate size and checking cost unresolved.
