# A 63,000-agreement list bound using 56 shortening choices

Draw n = 12,582,912 independent uniform elements of the base field
of size 2⁶⁴. Use polynomial tuples of degree below k = 24,838,
allowing extension coefficients. Require distinct evaluation points
on the union of marks. Outside probability **7,507 · 2⁻²⁸⁰**, every
common table has at most **2⁷⁷** distinct tuples marking m = 63,000
agreements each. The table, labels and marks may follow the draws.

The marked radius increases from [99.49535%](RadiusSecant.md) to
**99.49932%**. The protocol keeps its allowance of 20 repeated
positions per layer. This result is a paper proof with numerical
certificates.

## More choices at the same per-slot cost

Use the 45 auxiliary bounds of [RadiusLadder](RadiusLadder.md), the
three in [RadiusDual](RadiusDual.md), and eight more below. Each new
row uses the same first 45 bounds and the proof of RadiusDual with
L = 240. The cap for dimension j and j+g marks is 2^b.

| g | j | b | Trials |
|---:|---:|---:|---:|
| 20,000 | 10,200 | 1,761 | 88 |
| 22,000 | 11,400 | 1,730 | 86 |
| 24,000 | 13,000 | 1,705 | 91 |
| 26,000 | 14,300 | 1,679 | 91 |
| 28,000 | 15,700 | 1,655 | 96 |
| 34,000 | 20,200 | 1,593 | 82 |
| 35,300 | 21,300 | 1,581 | 91 |
| 37,000 | 22,600 | 1,566 | 84 |

In the main experiment give the ordinary branch probability 1/8
and each of the 112 branches in the 56 pairs probability 1/128.
This sums to one. The factor 1/2 for avoiding accidental matches
in [RadiusClosure](RadiusClosure.md) still fits the eight-bit debit.

Split the excess range at every eligible gap, as in RadiusLadder.
On each interval select the largest available dimension at its left
endpoint, breaking ties by smallest cap. At the right endpoint take
the better of the ordinary chord and this row, using the latter
only if it passes the nonnegative intercept test. The selected row
is fixed independently of the odds. Any single admissible row gives
a lower bound, so this selection saves computation. Use the same
two rates and gain as [RadiusSplit](RadiusSplit.md).

For example with W = 2 and a 5,000-bit loss at the clipping threshold,
the following slopes in bits per excess hit are rounded down. Use
the same selection rule in all three columns.

| Late rate | 45 rows | 48 rows | 56 rows |
|---:|---:|---:|---:|
| .004 | 4.9329 | 5.0512 | 5.1161 |
| .008 | 4.4036 | 4.4912 | 4.5613 |
| .016 | 3.8713 | 3.9278 | 3.9719 |

## Bounding the repeat cost

Suppose a larger list exists. Use the entropy maximizer with η = 1/10,
p = m/n, a = k/m and site masses y/m from [RadiusTilt](RadiusTilt.md).
The endpoint argument bounds every atom by 1/15,000 since

    2⁷⁷ p¹⁰ > max(1, 15000 · .395¹⁰),   a + 1/15000 < .395.

Put z = y exp(3(.395−y)). Reuse the three trials of RadiusSecant
with the new parameters and threshold .31. The directed check
excludes E z ≥ .31. Hence the repeat probability is at most
2⁻⁷⁷ (E z / p)¹⁰ < 1/180,000, so E y ≤ a. The two-tangent calculation
uses upper bounds 3.95 and 6.06 on 10a and 10(1−a).

Partition E log₂(a/y) into 24 bands of width .27 starting at zero.
This covers all possibilities by Jensen and E(p/y) ≤ 1. In bands
8 through 13 inclusive, numbered from one, split at E z = .26.
Use .20 in the others. Below or at these thresholds the same
tenth-power inequality bounds repeats by 1/1,000,000 or 1/14,000,000
respectively. Above the applicable threshold use 1/180,000.
The root cut alone selects the debit. At boundaries either adjacent
case applies with its own split.

Apply [RadiusSlots](RadiusSlots.md) with the clipping and loss updates
of RadiusSecant and RadiusLadder, allowing trials up to 3,200 slots.
The same nonnegative combinations of normalized trial scores and
constraints give strict positivity throughout the frequency range,
contradicting nonpositive expectation. The 766 leaves use 3,932
trials. The auxiliary rows use 2,612 + 251 + 709 = 3,572 trials.
Including the three tilt trials gives 7,507. Together with
[RadiusRungs](../Radius.md) and [RadiusRipple](RadiusRipple.md)
the count is 10,886, below 2¹⁶.

Run `python radius_slots.py --mesh` with assertions enabled, NumPy
and GCC. This checks the [auxiliary rows](../radius_mesh.json), the
shared dependencies and the [main trees](../radius_mesh.jsonl.gz).
Run `python radius_mesh.py` for the shortening comparison.

## Size model

Run `python radius_move.py --mesh --extra`. Use 63,000 / 5,600 / 510
marks with 14/11/9 draws. Commitment work remains 71,827,453
permutations. The L0 ticket increases to 8,026,972,939,307. Minimum
widths stay at 230/234/233 bits. In the independent geometric model
mandatory exhaustion is below 7.97 · 10⁻¹⁷, and at 28.3 million trials
the mandatory tail is below .000007016. With the optional window
limits 22/23/25 the tail bound is below .00008722.

| Seed | Samples | Mean bytes | Minimum bytes | Mean trials | p99 trials rounded up |
|---:|---:|---:|---:|---:|---:|
| 571019 | 200,000 | 34,187.13 | 33,017 | 22,309,309 | 27,238,165 |
| 820173 | 200,000 | 34,186.94 | 32,752 | 22,293,738 | 27,238,233 |

The mean of 34,187.03 bytes exceeds 32 KiB by 1,419.03 bytes.
Only sample 13,171 (zero-based) of the second seed fell below
the target, with 19,994,918 modeled trials. This is a simulated
sample. No proof was generated or timed. The individual screens
for dropping one draw give 45,081 / 3,926 / 240 marks with the
other two layers held fixed, from `python radius_move.py --mesh`.
