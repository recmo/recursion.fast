# Interpolate the two-hit mean in the number of pairs

Keep the [two-block debit](RadiusBlocks.md) and its crossing
μ_c ≤ a ≤ μ_b, with 1 ≤ c < b. A trial ends at c or at t ≥ b.
Only the lower bound on the clipped means changes.

## One chord for a whole crossing

At each site y the two-hit probability satisfies

    h_{i+1} − h_i = i y² (1−y)^{i−1}      (i ≥ 1).

Thus for c ≤ i ≤ j < b the increments satisfy
j(h_{i+1}−h_i) ≥ i(h_{j+1}−h_j). This comparison survives
averaging over sites. Fix c ≤ r ≤ b and sum over c ≤ i < r
and r ≤ j < b. The increments telescope, giving

    (P_b−P_r)(μ_r−μ_c) ≥ (P_r−P_c)(μ_b−μ_r),
    P_i = i(i−1).

The factor two in P cancels. Set w_r = (P_r−P_c)/(P_b−P_c).
Both μ_r and a are at least (1−w_r)μ_c + w_r a. So is
their minimum. Write d = b−c. Summing from c through b−1 gives

    K = Σ(1−w_r) = d − (d−1)(b+2c−2)/(3(b+c−1)).

For example, the closed form follows by telescoping
3P_i = (i+1)i(i−1) − i(i−1)(i−2).
With D(t) = Σ_{i<t} h_i, the site expression whose mean lower
bounds the clipped sum is now

    D(c)                                      for t = c,
    D(c) + (t−c) a + K (h_c−a)               for t ≥ b.

Indeed the prefix before c is unclipped and the suffix from b
contributes a in every slot. The inequality is at the mean.
Pointwise signs of h_c−a are irrelevant. In particular we may
round K **up** to the next multiple of 1/U, with U = 2²⁴.
The rounded coefficient is shared by all late trials in this
crossing. No new logarithms, powers or frequency cuts are needed.

## Collecting coefficients

In the [scaled calculation](RadiusScaled.md) let s be the early
debit slope and r the late slope for a particular trial. After
subtracting the debit, the coefficient of D(c) in either branch
is 1−s. For a late trial the coefficients of D(t), D(b), h_c and
−h_b are r, −r, cs+K and (t−b)r respectively. The constant
contains (t−c−K)a in place of (t−c−1)a. Hence the D(c) coefficient
is always nonnegative and the D(b) coefficient always nonpositive.
The same two error directions suffice for every crossing.

Start the first bracket at c = 2. Indeed h₂(y) = y² ≤ y on [0,1]
and the [atom estimate](Radius.md) gives E y ≤ a. This skips the
vacuous first increment and needs no extra assumption. The final
crossing exclusion still has no trials.

## What the smaller certificate checks

Use the [L0](radius_crossing0.json) and [L1](radius_crossing1.json)
witnesses. Each row keeps its original gap, degree, exponent and
order. Nearby crossings were merged and nonnegative weights chosen
by linear programming on a sample of frequencies. No optimizer or
sampled inequality is trusted. The integer replay recomputes all
prices and checks the full dyadic cover with the new chord. It
also checks each row's trial set is a subset of its original set.
Run from this directory with assertions enabled.

    python radius_scaled.py --crossing --cover-lean
    python -m unittest test_radius_scaled

| Quantity | Scaled baseline | Pair chord |
|---|---:|---:|
| Auxiliary trials L0 / L1 | 485 / 157 | 334 / 124 |
| Crossings including exclusions | 503 | 326 |
| Trial occurrences in mixtures | 2,243 | 1,406 |
| Accepted cells L0 / L1 | 18,719 / 5,360 | 11,552 / 4,282 |
| Length evaluations, t ≥ 2 | 171,232 | 113,924 |
| Distinct interval and length pairs | 82,482 | 66,128 |
| Distinct powers | 55,356 | 47,127 |
| Shared tree nodes | 2,327 | 2,455 |

The smaller trial sets give an exception bound of
(334 + 323 + 124 + 269 + 326) · 2⁻²⁸⁰ = **1,376 · 2⁻²⁸⁰**,
including L2. Main agreements, list sizes, trials, prices and
modeled transcript size stay unchanged. The two counts of 326
are unrelated. Crossing brackets carry no separate probability fee.

[RadiusPairChord.lean](RadiusPairChord.lean) proves the start at two,
the normalized increment identity, monotonicity of the slope and the
summed late bound for the actual rounded coefficient. The proof uses
the slope at r to compare the two telescoping sums. The module took
113 ms in a local kernel replay. The tree identity took 108 ms median
type checking. These timings omit all the local integer comparisons.
The [two-division power calculation](RadiusPowerBlock.md#complete-arithmetic-replay)
now checks all cells and coverage together in Lean. The [adaptive partition](RadiusWide.md)
uses 9,554 cells. Lean checks the [prices and payments](RadiusPowerBlock.md#one-protocol-per-distinct-auxiliary-trial)
for every crossing.
