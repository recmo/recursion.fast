# A larger L2 radius from selecting extra interpolation checks

Take n = 2,490,368 independent uniform evaluations from a set of
Q = 2⁶⁴ distinct field elements. Except with probability at most
1,091 · 2⁻²⁸⁰, every common table has at most 2⁷⁶ distinct polynomial
tuples of degree below k = 101 with m = 560 marked matches per label,
assuming distinct evaluation points on the union of the marks. All
choices of labels, table and marks can follow the draws.

This raises the unrestricted L2 marked error radius from 99.97719%
at 568 in [RadiusIdentity](RadiusIdentity.md) to **99.97751%**.
There is no frequency or overlap assumption. Protocol draw prices
separately allow 20 positions for repeated evaluation points.

## Select the extra sites after sampling

Use the L2 sublist, fractional prefix, and random rounding of
[RadiusCut](RadiusCut.md), with ρ = 1.334, u = 4, b = ρk,
ε = .1055, λ = .3341 and β = .820. Write M for the size of the
maximizing sublist and j for the rounded prefix size. Each label
has C ≥ k marked prefix sites. Over a uniform label and the rounding,

    E C = b,    E (C−h)₊ ≤ D(h) = b⁴ · 27/(256 h³)

for each positive integer h, by [RadiusBasis](RadiusBasis.md).
Use its product prior for interpolation with inside mark probability
q, keeping masks with at least k hits per slot. Each outside site
describes at most one pair. This relaxation still has mass at most
one because the prior was a probability before discarding masks.

Order t distinct sampled labels. For a slot let F count prefix
marks of this label missing from **all earlier full mark sets**.
Set

    z = min(C−k,F).

Fix z of those fresh marks and choose any k of the remaining C−z
marks. The transmitted subset contains k+z sites. No additional
description is needed to tell which were fresh.

For a fixed description, require each slot to have at least its
transmitted size minus k sites absent from earlier transmitted
subsets. Thus every description constructed above passes. Condition
on the prefix locations. In each slot the constraints that the
transmitted table values interpolate have rank z even after
restricting to z fresh columns. Indeed, a kernel vector supported
on those columns comes from a polynomial vanishing at the remaining
k distinct sites, hence is zero. Earlier rows vanish on those
columns. The combined rank is at least Z = Σ z. Quotienting by the
common polynomial leaves at most j−k−Z parameters. As in
[RadiusFresh](RadiusFresh.md), the probability bound for s outside
pairs is

    (n+1) (Q/W)^(j−k−Z) ((k+W)/Q)^s.

Infeasible descriptions contribute nothing. All slots identify their
label by interpolation in the fixed original table. Therefore the
full falling-factorial gain of RadiusIdentity applies to this family
of descriptions as well.

## Paying for the extra marks

In comparison with choosing any k of C, there are still binom(C−z,k)
choices in the slot. The multiplicity loss is at most (k+1)^z,
since binom(h,k)/binom(h−1,k) = h/(h−k) ≤ k+1 for h>k. The prior
changes by (q/(1−q))^z. The probability bound improves by (Q/W)^z.
With base-two logs the net additional score is at least R Z, where

    R = log₂[Q q / (W(1−q)(k+1))].

Only trials with positive R are used. This gives credit at every
slot where the realized sample provides a fresh independent check.

To lower bound the gain, first sample independently with replacement.
Write v = 1−k/C. We have z ≥ v F, so each inside site contributes at
least the v of its first hitting label to this lower estimate, taking
zero if unhit. With y the frequency in the sublist, let

    G(y) = (1−(1−y)^t)/y.

For H ≥ 0 and 0 ≤ α < 1 use the RadiusFresh inequality

    v G ≥ v H − α (H−G)₊ − H (v−α)₊.

Summing over the marks of a uniform label gives the expectation
bound because summing the chance of no earlier hit over all t
positions gives G. Now C v = C−k and C(v−α)₊ = (1−α)(C−k/(1−α))₊.
With h = floor(k/(1−α)), average also over the rounding. Correct
duplicate draws by replacing a repeated assigned identity by a
uniform unused one. Each replacement changes the first-hit weight
only on the old or new marks, at most 2m total. Hence for M ≥ N
and site law * assigning mass y/m with fractional prefix indicator P,

    E_distinct Z ≥ H [b−k−(1−α)D(h)]
                  − α m E_* [P (H−G(y))₊] − 2m binom(t,2)/N.

Multiply by the rounded-down nonnegative R throughout. This is safe
even when the lower estimate is negative because Z ≥ 0. The outside
pair repair cost and the identity credit t log₂(N−t) are unchanged.

## Finite certificate

For fractional width w let x=w/b. Comparison with the entire list
gives M ≥ 2⁷⁶ (x m/n)⁴. Split into three ranges to improve the
identity credit for wide prefixes. For a finite upper endpoint c
use the additional inequality E_* [P/y] ≤ bc/m. The range endpoints
can belong to either adjacent range.

| x | N | Bands | Trials | Adaptive interpolation trials |
|---|---:|---:|---:|---:|
| 1 through 2 | 193,186,897 | 31 | 76 | 0 |
| 2 through 42 | 3,090,990,371 | 44 | 218 | 78 |
| 42 and above | 601,138,898,373,653 | 117 | 797 | 398 |

Use the same prefix, trimmed and ordinary interpolation trials as
RadiusIdentity, with the same 280-bit reserve and support adjustment.
The new rows tagged a append 100α and 10⁸H to an interpolation row.
The maximum t used is 44,581. The other fields in
[radius_adaptive2.json](../radius_adaptive2.json) follow the region
format of RadiusPredict and the run lengths of RadiusCut.

Run `python radius_blend.py 2 --adaptive` with assertions enabled.
This uses cc to build [radius_clip.c](../radius_clip.c) in a temporary
directory for the long sums of the RadiusCut tangent bounds.
Zero-hit and one-hit probabilities at the two interval endpoints
use outward integer rounding at scale 10¹⁰. Tangent coefficients
are rounded down at scale 10⁷ and the pivots are rounded to shrink
the positive parts. The exact tangent is concave, so lower estimates
at both endpoints of the enclosing interval suffice. The kernel
uses signed 64-bit arithmetic with overflow trapping. The coefficient
bound 4000 · 10⁷ and arguments at most 10⁷ keep even the intermediate
products below 2⁶³. For the occupancy recurrence each updated value
is a rounded convex combination in [0,10¹⁰] with denominator 10⁸.

As a sensitivity check, for the last range and frequency band
[581859,614674] in units of 10⁻⁸, the normalized lower bound is
above .0942. Replacing just the adaptive rows by ordinary
interpolation with identical parameters and weights lowers the
computed bound to about −.0774. This tests those particular weights.

## Modeled size and search

Combining with the L0 and L1 counts in [RadiusStride](RadiusStride.md)
gives 8,860 + 41,451 + 1,091 = 51,402 trials. With the three
duplicate allowances the total bound remains below 4 · 2⁻²⁶⁴.
The draws stay at 15/11/9, with 16,568 fixed bytes and 71,827,453
commitment permutations. The L2 ticket becomes 24,881,499,332,067.
Minimum widths remain 234/232/233 bits. The independent geometric
model bounds mandatory exhaustion by 5.60 · 10⁻²² and mandatory work
above 28.3 million trials by 2.15 · 10⁻¹⁶. The separate thresholds
for one fewer draw are now 67,265 / 3,964 / 244 agreements.

Run `python radius_move.py --adaptive` for the threshold screen and
`python radius_move.py --adaptive --extra` for the larger holdouts.
Each row averages seeds 571019 and 820173 with 200,000 samples each.
The p99 column uses the larger of the two, rounded up.

| Optional windows | Mean bytes | Mean trials | Higher p99 trials |
|---:|---:|---:|---:|
| 24 | 34,831.91 | 22,005,724 | 26,197,364 |
| 25 | 34,822.33 | 22,738,776 | 27,244,508 |
| 26 | 34,813.14 | 23,448,292 | 28,292,533 |

At 24 windows the mean size is about 3.89 bytes below the previous
25-window result with about 109,000 fewer trials on average. At
25 windows the mean saving rises to 13.47 bytes while mean work
increases. No holdout reached 32 KiB. These are selector simulations.
Verifier and secure-step timing still require native measurements.
