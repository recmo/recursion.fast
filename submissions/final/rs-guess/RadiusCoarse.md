# Larger groups for the same agreement

The measurements below use the earlier fee and search grid. The
[current replay and costs](RadiusPipeline.md#from-cells-to-endpoint-signs)
use the exact seven-bit fee and the rational tilt in the grid search.

Use the [sparse theorem](RadiusSparse.md) with its 67,200 and 5,880
marks, 80 and 77 list bits and the same log bands and cuts. Substitute
the [L0](radius_coarse0.jsonl.gz) and [L1](radius_coarse1.jsonl.gz)
witnesses. The new trial counts are 323 and 269. Including the same
auxiliary and L2 proofs gives the exceptional probability bound

    (485 + 323 + 157 + 269 + 326) · 2⁻²⁸⁰ = 1,560 · 2⁻²⁸⁰.

The [modeled transcript](RadiusSparse.md#modeled-transcript-cost) is
unchanged. The extra space saved here is in the soundness certificate.

## One square for the group mean

Use the [block sums](RadiusJump.md#one-concatenation-identity) once
per supplied group. Each group uses common clipping prices, shapes
and corrections for r consecutive predecessor counts. There is no
extra midpoint split. Recompute the empty mass, suffix prices,
shortening chord and repeat charge from the new groups.

Fix one threshold. Use E for the site average and a bar for the
average over the group. Write uᵢ for the tail at a site, μᵢ = E uᵢ
and V(u) = Σᵢ (uᵢ−ū)². Centering commutes with E. Applying the
square inequality to each centered coordinate gives

    Σᵢ μᵢ² = r μ̄² + V(μ) ≤ r μ̄² + E V(u).

Let C be the signed constraints with E C ≤ 0. For the group's
center z and nonnegative correction vectors λ,ρ put

    R = max(0, ū−z−λ·C, z−ū−ρ·C).

Then E R ≥ |μ̄−z|, so (μ̄−z)² ≤ E R². Writing T = Σᵢ uᵢ gives

    Σᵢ μᵢ² ≤ E [2zT − r z² + r R² + V(u)].

[RadiusGroup.lean](RadiusGroup.lean) checks this bound and its
substitution in the grouped clipping formula below. It only uses
the sum identity T = r ū, avoiding division by a group length.
[RadiusPriced.lean](RadiusPriced.lean) applies this estimate to
[expected payments](RadiusDeletion.md) while allowing the pair price
to vary inside the group. Only one maximum uses the trial corrections. V(u) is shared by all
trials using this range and threshold.

## One polynomial for all clipping choices

Every slot uses the same [selection rule](RadiusChoice.lean).
A negative shape −i−1 selects row i in the certified table.
Zero selects the line aS. A positive shape selects a second-moment
bound with d equal to the shape divided by 10⁶. Write the selected
polynomial as Q(S) = c + bS − hS² with h ≥ 0. For the last case take

    c = a/2 − d/4 − a²/(4d),
    b = 1/2 + (2a−η)/(4d),     h = (1−η)/(4d).

In the notation of the [endpoint check](RadiusChecks.md#main-rows),
set T = (S−a)²+ηS(1−S). Then Y = S+a−2Q(S) = (d²+T)/(2d).
The two inequalities follow from T ≥ 0 and (d²−T)² ≥ 0.
The line follows from aX ≤ min(X,a) on the unit interval.
Thus all choices bound the same conditional expectation.

Take center zero in the [history potential](Radius.md#5-a-single-variance-calculation-for-both-hit-thresholds).
It gives E_history S² ≤ μ² + η E v immediately. Linearity and h ≥ 0
then give the [bound after averaging](RadiusHistoryClip.lean).
Summing over r slots gives

    r c + b Σᵢ μᵢ − h (Σᵢ μᵢ² + η E Σᵢ vᵢ).

Substitution gives the single site expression

    r(c + h z²) + (b−2hz)T − h (r R² + V(u) + η Σᵢ vᵢ).

Combine the linear terms **before** rounding. For b−2hz ≥ 0 use
the lower T throughout the linear terms, otherwise use the upper T.
This permits cancellation even if b and 2hz are both large. Compute
the bounds on R and V independently of that choice.

## Variation at the two frequency endpoints

Use the [uniform errors](RadiusJump.md#one-error-per-block) L,U
for a whole block. At an interior frequency with interpolation
parameter t write the actual vector as

    u = (1−t)(u⁰ + e) + t(u¹ + e),     −L ≤ eᵢ ≤ U,

where u⁰ and u¹ are the exact endpoint vectors. This uses the same
residual vector at both ends. Since centering is linear, V is convex
by the square inequality. It suffices to bound V at each perturbed
endpoint. Likewise bound the two arguments of R at each end with the
directed constraints, then apply convexity of the squared maximum.

At one end let x,y bound the first and last exact tails from below
and above. By monotonicity of the exact tails, every perturbed
coordinate wᵢ lies in [X,Y] = [x−L,y+U]. Let B,D bound Σᵢ wᵢ from
below and above, using the directed block sums minus rL or plus rU.
Thus R uses D/r for its positive slope and B/r for its negative
slope, with outward rounding. Summing (Y−wᵢ)(wᵢ−X) ≥ 0 yields

    V(w) ≤ r(Y−w̄)(w̄−X) ≤ (rY−B)(D−rX)/r.

Both factors are nonnegative. Round the quotient up. This proof
also covers a singleton and equal endpoints. The separate history
variance Σᵢ vᵢ still uses the [first factor bound](RadiusJump.md#history-variance).
All remaining terms now have affine bounds at a common interpolation
parameter, so the two weighted sign checks suffice.

To find the witnesses, we tried dividing each range of indices
[2ⁱ,2ⁱ⁺¹) into one, two, four or eight equal parts, stopping at
individual indices and truncating the last part to the trial length.
Here indices start at zero. We averaged the second-hit probabilities
with weights proportional to the predecessor count, averaged the late
probabilities uniformly and tried the middle slot's corrections.
We also allowed the old group boundaries. Linear programming on sampled
frequencies selected trial weights. Only the resulting integer data,
their validity checks and the full interval covers enter the proof.

## Collect terms before evaluating either endpoint

The [coefficient calculation](radius_collect.py) uses only integer
arithmetic. It groups terms within one leaf by the first predecessor
count and length, even when the trials have different probabilities.
The two tails in a range have sums T₁ and T₂. Let Dᵢ be the
probability of exactly one hit at the i-th position in this range,
numbered from zero, and W = Σ i Dᵢ. For each threshold put

    Hⱼ = V(uⱼ) + η Σᵢ vᵢⱼ.

The cost with first-hit price p + i d and linear two-hit coefficient
β has the identity

    Σ (p + i d) Dᵢ + β T₂ = d W + p T₁ + (β−p) T₂.

Indeed Dᵢ is the difference of the one-hit and two-hit tails.
Add the clipping terms using the formula above. For each threshold,
if the trial pays γ times its clipping bound, add

* γ r(c + h z²) to the constant,
* γ(b−2hz) to the coefficient of Tⱼ,
* γ h to the debit for Hⱼ,
* γ h r to the debit for that trial's R².

Multiply all contributions by their trial weight and normalization
before summing. The result is one constant per leaf, five scalar
coefficients per distinct range and one squared maximum for each
nonzero curvature. This removes all divisions by trial lengths and
by moment parameters from the endpoint calculation. Each R retains
its own center and signed corrections.

For the integer check, multiply the leaf score by 100. Use the
[common denominator](RadiusPrices.md#collect-coefficients-with-a-bounded-denominator)
for one threshold of one group. Floor each signed contribution,
including its constant, before adding across trials. Equivalently,
round each nonnegative debit magnitude up. This works
because W, Tⱼ, Hⱼ and R² are nonnegative at the **true frequency**.
Only then use the sign of each rounded coefficient to select its
affine bound. A negative lower endpoint from interpolation is harmless.
The [integer evaluation](radius_collect.hpp) uses 10⁻⁷ units for
linear quantities and 10⁻¹⁴ for squares. It inspects only the two
ends of each cell.

Zeroing a correction coefficient simply chooses another nonnegative
vector in the group-mean inequality. We tried removing individual
entries in order of their estimated cost at tight endpoints and
replayed the resulting witnesses from scratch. A hard limit of two
entries per vector had missed the sampled margin on 167 leaves.
The retained vectors have up to five entries.

The [Lean coefficient proof](RadiusGroupPrice.lean) works in the
witness's native units, with centers divided by 10⁶. The integer
[fee](RadiusGroupFee.lean) uses floor(−x) = −ceil(x) for the repeat
charge. [Summing over the groups](RadiusGroupTotal.lean) then
dividing by the positive trial denominator proves that this rounded
score is a lower bound. [Grouping by range](RadiusGroupMerge.lean) preserves the total.
The [common slope](RadiusGroupBucket.lean) selects the bound for
each tail only after all signed linear terms have been added.

## Sharing the calculation

At a fixed frequency z, the block triple (H,S,W) depends only on
length. Cells sharing z can use the same triple even when their other
endpoints differ. This applies to the rounded triples too, because
the rounding scale and halving rule are fixed. Keep the interpolation
errors and signed constraints specific to each cell.

Only a group length needs S and W. A group offset, cut or power
in a curvature bound needs just H. Projecting the concatenation
identity to its first coordinate gives Hₐ₊ᵦ = Hₐ Hᵦ. For each z
take the set of requested lengths and the subset requiring sums.
Close each under the two half lengths. In descending order every
child is strictly smaller than its parent for lengths at least two,
so one pass suffices. Compute a full triple for the second closure
and just H for the remaining lengths. Induction on length shows the
results equal the corresponding coordinates of the full calculation.
The frequency sharing and projections can be implemented independently.

Within a cell the two tails, error estimates, variance bounds and
price moments for a given range are reusable across trials. The
centers and corrections still belong to individual trials.

## Replay

    python radius_slots.py --core --coarse
    python radius_slots.py --rungs --coarse
    python -m unittest discover

The replay uses full triples and counts the requests needed by the
projected calculation. Failed bisection attempts are excluded.
The last two rows below count each frequency once per layer.

| Quantity | L0 | L1 | Total |
|---|---:|---:|---:|
| Leaves | 180 | 121 | 301 |
| Main trials | 323 | 269 | 592 |
| Groups in witnesses | 5,827 | 5,866 | 11,693 |
| Correction coefficients | 27,928 | 29,460 | 57,388 |
| Compressed witness bytes | 272,792 | 274,336 | 547,128 |
| Accepted intervals across leaves | 15,056 | 11,120 | 26,176 |
| Range evaluations at accepted ends | 766,898 | 854,964 | 1,621,862 |
| Squared maxima | 2,114,916 | 2,495,858 | 4,610,774 |
| Correction terms evaluated | 5,170,322 | 6,486,482 | 11,656,804 |
| Distinct (cell, range) pairs | 84,826 | 98,923 | 183,749 |
| Full joins | 25,971 | 37,039 | 63,010 |
| Additional H products | 132,568 | 139,154 | 271,722 |

Before pruning corrections and collecting coefficients the same
11,693 groups used 74,457 correction coefficients, 28,303 intervals
and 2,524,626 group evaluations. The new witnesses eliminate 23%
of the coefficients and the collected calculation needs 36% fewer
range evaluations. The number of maxima falls by only 9% because
different trial corrections on the same range still require separate
squares.

## Lean cost of the block data

Run `taskset -c 3 python radius_join_kernel.py` on a host with CPU 3
available. The local medians in milliseconds for 96 frequencies were

| Returned coordinates | 0 doublings | 6 doublings | 12 doublings |
|---|---:|---:|---:|
| H, S, W | 21.9 | 115.0 | 174.0 |
| H | 16.6 | 45.8 | 66.5 |

Subtract the zero-step time, divide by the number of doublings
and multiply by the corresponding counts. The two depths project
to **20–24 seconds** combined for this part. The benchmark uses
Lean kernel reduction on repeated equal halves. General joins,
sharing, table access, decoding, clipping and checking the rest of
the certificate still require a combined measurement.

## Lean cost of the maximum

Run `taskset -c 3 python radius_clip_kernel.py` for the
[synthetic arithmetic benchmark](radius_clip_kernel.py). The
local medians in milliseconds for three kernel checks were

| Formula | 0 calls | 1,536 calls | 3,072 calls |
|---|---:|---:|---:|
| Secant of the squared maximum | 2.58 | 62.3 | 109.0 |
| Squared maximum of the mean | 2.50 | 23.9 | 49.4 |

Both calculations use group length 20 and return sums in squared
integer units. The new one takes the rounded mean bounds as inputs.
Subtracting the controls gives 14–15.3 microseconds per new call.

## Cost including corrections

For a closer approximation, run
`taskset -c 3 python radius_correction_kernel.py`. The
[benchmark](radius_correction_kernel.py) takes 32 equally spaced
non-chord slots from each layer in witness order. It uses their actual
centers and integer correction weights, with synthetic constraint
values, mean bounds and a fixed multiplier for the square. The
64 slots contain 157 coefficients, or 2.45 per square compared
with 2.53 across the replay. The code specializes the formulas to
the selected coefficients. It excludes witness decoding and lookup.

For integer mean bounds L,U and correction scale D = 10⁶, write
A and B for the two integer dot products before division. Compute

    ceil(max(0, D(U−z)−A, D(z−L)−B) / D).

This equals the maximum obtained by subtracting the two downward
rounded dot products separately, since rounding up commutes with
a finite maximum and U,z,L are integers. To use natural numbers
translate every constraint by a common offset making it nonnegative.
Add the offset times the sum of its weights back to the constant
on each branch. Truncated subtraction implements the maximum with
zero. This is the same arithmetic as the integer witness test.

The local median type-checking times were 4.38 ms for the control,
89.8 ms for 2,048 calls and 149 ms for 4,096 calls. Subtracting the
control gives 35–42 microseconds per corrected square. At 4,610,774
calls this projects to **163–192 seconds**. This includes the cost
of the squared maximum above. It replaces that estimate in a budget.
The combined projection with block data is 183–216 seconds, excluding
range construction, the remaining affine sum, auxiliary proofs,
decoding, the existing certificate and comparator overhead. The full
600-second kernel limit remains unverified.

The [batched sign test](RadiusBatch.md) removes the last division and
reduces the projected cost of these squares to 13.4–15.2 seconds.

The [uniform history variant](RadiusRange.md) avoids multiplying
affine bounds when estimating the history variance.

## Sharing a corrected mean between trials

Fix the leaf, the predecessor range and the hit threshold. The
conditional mean uses only these data and the law on labels.
The linear prices and clipping polynomial may differ between trials.
The bound on the squared mean holds for **any** one center z and
pair of nonnegative correction vectors at that leaf. Thus choose
the same z and corrections for all these trials. Recompute each
trial's constant and linear term with that choice. With directed
square prices wⱼ the remaining sum becomes

    Σⱼ wⱼ R² = (Σⱼ wⱼ) R².

This uses distributivity after rounding the individual prices. It
needs no comparison between different centers. Changing the center
can weaken the numerical bound, so the resulting scores need a
fresh cover. The experiment chooses the center and corrections of
the largest square price in each range and threshold. The proof
does not depend on the choice rule.

This choice **failed** on the current witnesses. Of the 180 L0
leaves it changed 103, of which 57 failed the integer interval
test. Of 121 L1 leaves it changed 82, of which 52 failed. All
unchanged leaves still passed. For this comparison we kept the
first occurrence on a price tie, replaced the center and both
correction vectors on nonzero curvatures, and retained every
trial's own shape. The test stopped at the first failing unit
cell per leaf. This rules out that witness choice at the search
precision. The proof and current cost estimate keep the original
centers and corrections.
