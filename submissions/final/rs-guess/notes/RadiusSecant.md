# Two tangent lines for the conditional clipping loss

Take n = 12,582,912 independent uniform draws from the base field
of size 2⁶⁴. Use tuples of polynomials of degree below k = 24,838,
possibly over an extension. Each tuple marks m = 63,500 matches
with a common table, with distinct evaluation points on the union of
the marks. All tuples, table entries and marks can follow the draws.
The list cap remains 2⁷⁷.

## Estimating both sides of the threshold

Use the entropy maximizer at η = 1/10 from
[RadiusPartition](../Radius.md). Condition on any number of
predecessors. For either clipping calculation, let D be the set
of sites with enough previous hits (one for A, two for B). Put
a = k/m, let X be the fraction of a fresh label's marks in D,
and S its conditional expectation. We need E min(X,a).

Use (Y,b) = (X,a) or (1−X,1−a) and write x = E Y. In the first
case subtract E(Y−b)₊ from S. In the second subtract it from a.
By [entropy contraction](RadiusMoments.md), for any λ > 0,

    E exp(λY) ≤ (1+x(exp(λ/10)−1))¹⁰.

The existing exponential estimate dominates the positive part
using a single tangent line on the positive side. It loses the
entire exponential moment on the negative side. We can retain a
linear function there whose expectation is already known.

Fix t > 0, 1 < r ≤ exp(t) and u ≤ 1−rt/(r−1). For all real z,

    exp(z−u) ≥ 1−u+z + (r−1) z₊.

For z ≤ 0 take the tangent at zero to the exponential as a function
of its argument. For z ≥ 0 take the tangent at t. Its value is
exp(t)(1−u−t+z), which is at least r(1−u−t+z) since 1−u−t is
positive. The choice of u gives r(1−u−t) ≥ 1−u.

Apply this to z = λ(Y−b) and average. The loss is at most

    [exp(−λb−u)(1+x(exp(λ/10)−1))¹⁰ − 1 + u − λ(x−b)]
    / [λ(r−1)].

This is convex in x, so the resulting lower bound for clipped hits
is concave in S. Both endpoint checks on a grid cell use the same
parameters. Different cells may choose different tangents.

The [calculation](../radius_secant.py) uses floating point to propose
λ and t on grids of eighths and sixteenths. All accepted bounds
use integers at scale 10³⁰. To bound exp(q) above, take
(1−q/2⁴⁴)^(−2⁴⁴) and round up through the 44 squarings. Take the
reciprocal of the upper bound at −t rounded down for r, and round
1−rt/(r−1) down for u. The remaining operations round the numerator
and loss up. The [quadratic minorants](../radius_moments.py) then use
the better of this estimate and every previous bound, with the
same secant error allowance as RadiusMoments.

## Collision cutoffs

Write p = m/n and y for the site frequency. The entropy maximizer
has atoms below 1/18,000 by the same endpoint comparison, since

    2⁷⁷ p¹⁰ > max(1,18000 · .392¹⁰),   a + 1/18000 < .392.

Use z(y) = y exp(3(.392−y)) and the site law with masses y/m.
The [three small trials](../radius_secant_tilt.json) exclude E z ≥ .30.
By [RadiusTilt](RadiusTilt.md), the probability δ of two independently
sampled labels coinciding is bounded by 2⁻⁷⁷(E z / p)¹⁰. Two bands
use a higher cutoff to avoid charging long trials the full repeat
cost for laws with intermediate E z.

| Range of E log₂(a/y) | Cutoff for E z | δ at or below cutoff | δ above cutoff |
|---|---:|---:|---:|
| 2.70 to 3.24 | .24 | ≤ 1/2,500,000 | ≤ 1/270,000 |
| Remaining bands | .20 | ≤ 1/14,000,000 | ≤ 1/270,000 |

Both choices work at a shared entropy endpoint. The root cut alone
selects the repeat charge. All later cuts use positive predecessor
counts. Use the same shortening rows, slot prices, and directed
interval checks as RadiusPartition.

## Result

Run `python radius_slots.py --secant` with assertions enabled,
NumPy and GCC. The [weights](../radius_secant.jsonl.gz) cover 24 bands
of width .27, with 1,299 leaves, 6,622 main trials and 4,683,894
interval checks. Replacing just the improved quadratic intercepts
by their old values makes the sixth leaf on the low-collision side
of band 16 fail. This tests the dependence of these specific weights
on the clipping estimate.

Adding 984 original and 1,628 additional auxiliary trials plus the
three collision trials gives an exception bound of **9,237 · 2⁻²⁸⁰**
for exceeding the cap. This increases the marked radius from
99.49137% to **99.49535%**. The combined count with
[L1](../Radius.md) and [L2](RadiusRipple.md) is 12,616.
The [two-tangent limit](RadiusSecantLimit.md) explains why further
gains can come from analyzing multiple slots together.

## Joint model

Run `python radius_move.py --secant --extra`. Use 63,500 / 5,600 / 510
marks, 20 extra positions per layer, 14/11/9 draws, and the same
71,827,453 commitment permutations. The L0 ticket increases to
7,186,253,459,771 and the minimum widths stay at 230/234/233 bits.
Mandatory exhaustion is below 7.97 · 10⁻¹⁷ in the geometric model.
At 28.3 million trials the mandatory tail is below .00002427 and
the bound with 22/23/25 optional windows is below .00010447.

| Seed | Samples | Mean bytes | Mean trials | p99 trials rounded up |
|---:|---:|---:|---:|---:|
| 571019 | 200,000 | 34,199.67 | 22,302,408 | 27,238,281 |
| 820173 | 200,000 | 34,199.79 | 22,310,930 | 27,238,940 |

The estimated mean falls by 12.87 bytes to **34,199.73**, still
1,431.73 above 32 KiB. No holdout reached the target. Without
`--extra` the individual screens for dropping one draw give
45,081 / 3,918 / 240 marks. These are size and search estimates.
Verifier and secure-step times are unmeasured.
