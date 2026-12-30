# A larger unconditional L0 radius by revealing pairs in order

Draw n = 12,582,912 independent uniform points from Q = 2⁶⁴ distinct
field elements. Except with probability at most 13,912 · 2⁻²⁸⁰, every
common table has at most 2⁷⁷ distinct polynomial tuples of degree
below k = 24,838 marking m = 80,000 matches each, with distinct
locations on the union of marks. All choices of labels, table and
marks may follow the draws. This raises the L0 marked decoding
radius from 99.34038% at 83,000 matches to **99.36422%**. There
are no additional frequency or overlap assumptions.

Use the sequential exposure of [RadiusStages](RadiusStages.md) with
a single weight W throughout. This gives credit for eliminating a
coefficient before testing a fresh pair. It also permits an elementary
proof of the probability bound by the linear rank test from
[RadiusBarrier](RadiusBarrier.md).

## One trimmed pattern

Fix an ordered pattern on t abstract labels. Each occupied site
has at least two hits. Call a hit late if at least two earlier
labels already hit its site. Require at most k late hits per label.
Write s for the occupied site count, B for the late hit count and
K = (t−1)k. For an integer 2 ≤ W < Q−k define

    F = log₂(Q/(k+W)),    P = log₂(Q/W),

rounding F down and P up to multiples of 2⁻²⁴. Then

    Pr[separating realization with distinct occupied points]
        ≤ 2^[P(K−B) − Fs].

For tuples choose a scalar linear projection over an infinite
extension field preserving all differences between the t polynomials.
This avoids a finite union of proper subspaces. The event on the left
only requires existence of a scalar realization over that field.
Subtract the first polynomial from all labels.

Maintain a linear space of coefficient choices consistent with the
exposed equalities. Start with the first polynomial zero. At each
subsequent label add k coefficients and impose its late equalities
first. Compare to the first hit at each such site. The locations are
known because each was exposed on its second hit. Discard paths
with repeated occupied locations. The late equalities are independent
on the new coefficients by Vandermonde interpolation, so they remove
exactly their number of dimensions.

Now reveal each site whose second hit is on this label, one at a
time. Before revealing it, discard paths where the relevant two
polynomials agree identically throughout the current space. Otherwise
choose one element of that space where their difference is nonzero.
It depends only on the past. If the equality at the new location
does not increase rank, that difference vanishes there. The conditional
probability of this is at most (k−1)/Q by root counting. The new
location is uniform because the pattern and exposure order were fixed
in advance. If r is the rank increment, zero or one, then

    E[2^(F−P·r) | past] ≤ 2^F ((k−1)/Q + 2^(−P)) ≤ 1.

Discarded paths receive zero weight. The product over the s exposures
has expectation at most one by iterated conditioning. On a separating
realization the path survives and the pair increments sum to at most
K−B, by nonnegativity of the remaining dimension. This gives the bound.
Using the rounded-up P is valid because B ≤ K.

## From a pattern to a list

Use the capped entropy maximizer of [RadiusSpectral](RadiusSpectral.md)
with N = 2²³ and η = .104. The strict comparison log₂(nk/m²) < 54η
excludes capped atoms as there. This gives the same moment inequality
for the number of late hits, with the new m and η.

Use the mixture priors of [RadiusPrices](RadiusPrices.md). Keep the
first two hits on each multiply hit site, then choose any min(L,k)
of the L late hits in each slot. All these patterns meet the rank
lemma's hypotheses. The number of choices, the survival probability
of a specified late hit and the support of the patterns are unchanged.
Using the notation of RadiusPrices, replace the dimension reward
F(s+B−K)−GK by Fs−P(K−B). In particular the coefficient on B becomes

    c_b = P + R_r − β.

The site coefficients c_v and g_v are unchanged. The prior-weighted
sum over realized trimmed patterns of 2^[Fs−P(K−B)] has expectation
at most one. The checker conservatively retains the extra deduction
t log₂(nt+1) from RadiusStages, though the one-at-a-time proof already
bounds the expectation without it.

The score uses the same 160-bit loss allowance per deleted mark as
RadiusPrices. The checker verifies the component bounds with the new
c_b. The trial fee, including the 280-bit reserve, is

    n log₂(1−q) − P K − t log₂(nt+1) − 160 m binom(t,2)/N − 280.

The directed interval check and nonnegative constraint combinations
are as in RadiusSpectral. The mean log₂(a/y) ranges over 11 bands
of width .54, with a = k/m and y the site frequency. The data in
`radius_sequential.json.gz` give 2,338 leaves and 13,912 trials,
8,013 using multiple mask rates. Each leaf either excludes its site
law or forces a trial above the reserve. Markov's inequality and a
union bound over the fixed trials give the stated probability.

With 534 trials from [RadiusMiddle](RadiusMiddle.md) and 474 from
[RadiusIdentity](RadiusIdentity.md), the total including three
repeated-point allowances is at most

    14,920 · 2⁻²⁸⁰ + 3 · 2⁻²⁶⁴ < 4 · 2⁻²⁶⁴.

## Effect on proof size

Keep 15/11/9 draws, 20 extra positions per layer, 16,568 fixed bytes
and 71,827,453 commitment permutations. The L0 ticket threshold rises
to 44,570,655,664,617. The minimum widths become 233/231/233 bits.
In the model the probability of exceeding 28.3 million mandatory
trials is below 5.25 · 10⁻⁷ and the nonce exhaustion probability is
below 8.93 · 10⁻³⁶.

Each row averages two independent holdouts and rounds the larger p99 up.

| Samples per seed | Windows | Mean bytes | Mean trials | Higher p99 trials |
|---:|---:|---:|---:|---:|
| 50,000 | 25 | 35,020.07 | 22.430 M | 27,255,101 |
| 50,000 | 26 | 35,009.71 | 23.108 M | 28,301,703 |
| 200,000 | 25 | 35,018.79 | 22.412 M | 27,254,839 |
| 200,000 | 26 | 35,009.20 | 23.078 M | 28,300,333 |

At 25 windows the larger holdouts save 39.97 bytes on average
against RadiusMiddle. The remaining gap to 32 KiB is 2,250.79 bytes.
No sample reached the target. At 26 windows the higher p99 exceeds
28.3 million trials. With other layers held fixed, the individual
thresholds for dropping one draw are 66,930, 3,958 and 241 marks.
These are selector estimates. This configuration has no native
verifier or secure-step timings.

Run with assertions enabled in this directory.

    python radius_spectral.py --sequential
    python radius_move.py --sequential
    python radius_move.py --sequential --extra
