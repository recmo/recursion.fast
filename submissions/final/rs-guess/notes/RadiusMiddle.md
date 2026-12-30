# A larger middle-layer decoding radius at the same list cap

Keep the domains of [RadiusMove](RadiusMove.md). For L1 draw
n = 6,029,312 points independently and uniformly from a set of
2⁶⁴ distinct field elements. Except with probability at most
534 · 2⁻²⁸⁰, every common table has at most 2⁷⁷ distinct polynomial
tuples of degree below k = 1,556 marking m = 6,950 matches each,
with distinct locations on the union of marks. All choices of table,
labels and marks may follow the draws. The marked radius increases
from 99.88224% at 7,100 matches to **99.88473%**.

## Proof

Use [RadiusBasis](RadiusBasis.md) with u = 6, ρ = 1.2 and b = ρk.
The maximizing sublist has at least N labels as tabulated below,
where x is fractional prefix width divided by b and N is the floor
of 2⁷⁷(left · m/n)⁶ at the left endpoint. The rounded count C
satisfies C ≥ k because ρ(1−1/u) = 1. Its mean is b and its excess
at any positive integer h satisfies

    E (C−h)₊ ≤ D(h) = b⁶ 5⁵ / (6⁶ h⁵).

Use the [prediction trials](RadiusPredict.md) with ε = .0670,
λ = .2001 and β = .986. Add the [fresh rank trials](RadiusFresh.md)
with this sixth-power tail. The extra rank counts independent
constraints from early masks at coordinates unseen in prior masks.
Of 534 trials, 264 use this rank credit, 10 use ordinary interpolation,
127 use the prefix prior and 133 use trimming.

For clarity, the first-hit argument also works directly for a
uniform ordered sample **without replacement**. Fix the rounded
prefix. Write M for the sublist size. At a prefix site of frequency
y > 0, conditional on being hit in the first R slots, the first
hitting label is uniform among the My labels marking it, by symmetry.
The probability of at least one hit is

    1 − binom(M−My,R)/binom(M,R) ≥ 1 − (1−y)ᴿ.

If R exceeds M−My the numerator is zero. Otherwise each factor of
the miss probability is at most 1−y. A first hit earns weight
v = 1−k/C ≥ 0, so its expected weight is at least the independent
sampling value. Sum this over sites and apply the H, α inequality
of RadiusFresh with the D above. This removes any need for a
replacement debit on the rank credit. The checker conservatively
retains that debit. The separate outside-pair debit still applies.

| x | N | Bands | Trials |
|---|---:|---:|---:|
| [1,2] | 354,496 | 27 | 54 |
| [2,18] | 22,687,775 | 28 | 94 |
| [18,30] | 12,057,214,203,346 | 33 | 134 |
| [30,n/m] | 258,427,945,030,577 | 54 | 252 |

Run `python radius_blend.py 1 --fresh` with assertions enabled.
All 142 frequency bands have positive directed score after reserving
280 bits per trial. The minimum normalized lower bound exceeds .05871. Apply Markov's inequality and a union bound.
Adding [L0](RadiusPrices.md) and [L2](RadiusIdentity.md) gives
16,030 · 2⁻²⁸⁰. With the three repeated-point allowances the combined
cost is below 4 · 2⁻²⁶⁴.

## Effect on the selector

Run `python radius_move.py --middle` and add `--extra` for the
larger holdouts. Use 15/11/9 draws, 20 extra positions per layer,
16,568 fixed bytes and 71,827,453 modeled commitment permutations.
The L1 ticket threshold is 10,179,331,563,591 and the minimum
widths are 232/231/233 bits. The probability of mandatory search
exceeding 28.3 million trials is below 6.71 · 10⁻⁷ and the nonce
exhaustion bound is below 8.45 · 10⁻²⁵.

| Samples per seed | Windows | Mean bytes | Mean trials | Higher p99 trials |
|---:|---:|---:|---:|---:|
| 50,000 | 25 | 35,057.88 | 22.508 M | 27.258 M |
| 50,000 | 26 | 35,048.33 | 23.160 M | 28.302 M |
| 200,000 | 25 | 35,058.76 | 22.476 M | 27.256 M |
| 200,000 | 26 | 35,047.84 | 23.138 M | 28.302 M |

At 25 windows the two larger holdouts average 20.20 bytes below
RadiusPrices and 2,290.76 bytes above 32 KiB. No sample reached
the target. At 26 windows both p99 values exceed 28.3 M. With the
other two layers held fixed, the mandatory search screen requires
at most 66,930, 3,952 or 241 marks respectively to drop one draw
in L0, L1 or L2. These are individual thresholds. This paper
configuration has no native verifier or secure-step measurements.
