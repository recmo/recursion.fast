# Counting extra interpolation checks on fresh coordinates

At the [RadiusMove](RadiusMove.md) domains, lower the L0 mark
threshold from 90,500 to **88,100**, keeping the cap 2⁷⁷.
The L0 error radius increases from 99.28077% to **99.29984%**.
The L1 and L2 bounds are unchanged.

Use n = 12,582,912 independent uniform draws from a set of
Q = 2⁶⁴ distinct field elements. Except with probability at most
815 · 2⁻²⁸⁰, every common table has at most 2⁷⁷ distinct polynomial
tuples of degree below k = 24,838 with m = 88,100 chosen matches
each and distinct locations on the union of marks. All choices
can follow the draws.

## Additional rank

Use the maximizing sublist and rounded prefix of
[RadiusBasis](RadiusBasis.md), with u = 8, ρ = 1.143,
b = ρk, λ = .1431, ε = .0491. Write P for the rounded prefix,
j for its size and C for the number of prefix marks of a uniform
label. Then C ≥ k, E C = b and at each positive integer h,

    E (C−h)₊ ≤ D(h) = b⁸ 7⁷ / (8⁸ h⁷).

Expectations include the rounding. Use the same prior as the
interpolation trial. In the first R of t ordered slots allow any
inside mask of at least k sites. Require exactly k in the remaining
slots. Outside P use the same pairs. The prior has mass at most
one because it simply discards invalid masks.

Condition on the evaluation locations in P. For i ≤ R let Cᵢ
be its mask size and Fᵢ the number of its sites missing from all
earlier masks. Each mask imposes linear checks that the projected
table values there interpolate to degree below k. Discard masks
with repeated locations within a slot. Restrict its checks to the
Fᵢ fresh columns. A vector in this restricted kernel extends by
zeros to a polynomial evaluation vanishing on the other Cᵢ−Fᵢ
points. Hence the nullity is max(0,k−Cᵢ+Fᵢ). All earlier checks
are zero on these columns. The combined rank is therefore at least

    Z = Σ_{i≤R} min(Cᵢ−k,Fᵢ).

The common evaluation of a single polynomial is a k-dimensional
subspace of the kernel, since the first mask contains k distinct
locations. Subtracting the first polynomial fixes this freedom,
leaving at most j−k−Z parameters. Each slot still interpolates
linearly. The separating projection and weighted slice argument of
RadiusBasis therefore bound the conditional probability of a fixed
description with s outside pairs by

    (n+1) (Q/W)^(j−k−Z) ((k+W)/Q)^s.

## Expected rank credit

Take all prefix marks in the first R slots. Start with independent
uniform labels from the sublist, with replacement. For a label
U write v = 1−k/C. We have min(C−k,F) ≥ v F. In the resulting
lower bound each site contributes the weight v of its first
hitting label. With yₗ the retained frequency of site ℓ, put

    G(y) = Σ_{i=1}^R (1−y)^(i−1).

Conditioning on the current label, the chance of no earlier hit
at ℓ in slot i is (1−yₗ)^(i−1). Thus the expected lower bound is
E Σ_{ℓ∈P∩U} v G(yₗ). For H ≥ 0 and 0 ≤ α < 1 use

    v G ≥ v H − α (H−G)₊ − H (v−α)₊.

Indeed the deficit when G < H is at most the last two terms in
absolute value, by splitting v at α. Sum over marks, using
C v = C−k and C(v−α)₊ = (1−α)(C−k/(1−α))₊. With
h = floor(k/(1−α)) and site law Pr_*(ℓ) = yₗ/m, this gives

    A = H [b−k−(1−α)D(h)] − α m E_* [1_P (H−G(yₗ))₊]

as a lower bound, averaging the prefix rounding as well.

Repair each draw already assigned to an earlier slot by choosing
a uniform unused label. Conditional on the repaired past the next
label is uniform among unused labels, so each marginal stays
uniform. The expected number of replacements through slot r is
at most binom(r,2)/N for a sublist of size at least N. Changing
one of the first R labels affects the first-hit weight only at
sites in the old or new mask, losing at most 2m. The outside
pair reward is increasing and at most 64 bits, so each replacement
among all t slots loses at most 64m outside bits.

## Score and finite checks

Use every k-subset in the last t−R masks. In an early slot
there is one full mask. Its log prior changes by
(C−k) log₂(q/(1−q)), where q is the inside marking probability.
Keep the lower bound B on E log₂ binom(C,k) only for the last
t−R slots. Relative to the interpolation *lower bound*, including
its original 65m binom(t,2)/N debit, add

    A log₂(Q/W) + R [(b−k) log₂(q/(1−q)) − B]
      − 128m binom(R,2)/N.

The rank credit uses a downward log price, justified first by
nonnegativity of the actual rank. The repair debit uses the
upper price 64. The checker bounds decreasing G at each frequency
interval's upper endpoint. The new trial code is f with the
interpolation parameters followed by R, 100α and 10⁸H.

Use the remaining trials and frequency duals of
[RadiusPredict](RadiusPredict.md) with β = 1.194. For fractional
width w put x = w/b. The lower bound N is the floor of
2⁷⁷(left · m/n)⁸ for the left endpoint of each row.

| x | N | Bands | Trials |
|---|---:|---:|---:|
| [1,2] | 872,705 | 22 | 50 |
| [2,12] | 223,412,580 | 46 | 171 |
| [12,18] | 375,247,344,168,737 | 55 | 197 |
| [18,n/m] | 9,617,179,004,262,059 | 94 | 397 |

All 217 bands have positive directed score after reserving 280
bits per trial. The least normalized lower bound exceeds .05749.
Thus a bad list forces one of 815 prior sums of expectation at
most one to reach 2²⁸⁰. Markov's inequality and a union bound
give the stated probability. Including L1, L2 and repeats as in
RadiusMove costs at most 1,611 · 2⁻²⁸⁰ + 3 · 2⁻²⁶⁴ < 4 · 2⁻²⁶⁴.

## Effect on proof size

Keep 15/11/9 draws, 16,568 fixed bytes and the same commitment
trees. The L0 ticket threshold rises to 10,493,247,133,986 and
the minimum sibling widths are 231/230/233 bits. The probability
of mandatory work above 28.3 million trials is below .00004556,
and the nonce exhaustion bound stays below 2.54 · 10⁻³⁵ in the
independent search model.

Use the same two 50,000-sample holdouts as RadiusMove. The last
column is the larger of the two observed 99th percentiles.

| Windows | Mean bytes | Mean trials | Higher p99 trials |
|---:|---:|---:|---:|
| 20 | 35,244.38 | 19.454 M | 25.357 M |
| 22 | 35,217.63 | 21.008 M | 26.739 M |
| 23 | 35,205.02 | 21.777 M | 27.474 M |
| 24 | 35,192.57 | 22.519 M | 28.214 M |
| 25 | 35,180.86 | 23.268 M | 28.951 M |
| 26 | 35,171.03 | 24.023 M | 29.881 M |

On two additional 200,000-sample holdouts the 23-window mean was
35,204.20 bytes with higher p99 of 27.559 M. At 24 windows the
mean was 35,191.94 bytes with higher p99 of 28.282 M. The latter
has little margin against 28.3 M. At 23 windows the original two
holdouts save 36.42 bytes over RadiusMove with lower mean and p99
work. No holdout reached 32 KiB. These counts do not measure
verifier or secure-step time.

The [mandatory search screen](../radius_tail.py) shows why the
next draw is difficult. Change one draw count at a time and
require at most 1% probability of exceeding 28.3 million trials,
before optional work. The passing boundary is inclusive.

| Layer | Draws tested | Current m | Largest passing m | Tail at boundary | Tail one mark higher |
|---|---:|---:|---:|---:|---:|
| L0 | 14 | 88,100 | 66,684 | .99958% | 1.00050% |
| L1 | 10 | 7,100 | 3,924 | .98901% | 1.00031% |
| L2 | 8 | 590 | 238 | .98463% | 1.12175% |

## Reproduction

Run in this directory with assertions enabled.

    python radius_blend.py 0 --fresh
    python radius_blend.py 1 --move
    python radius_blend.py 2 --cut
    python radius_move.py --fresh
    python radius_move.py --fresh --extra
