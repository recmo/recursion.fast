# Combining prefix and trimmed patterns on one sublist

For each row take n independent uniform draws from a set of 2⁶⁴
distinct field elements.

| Layer | n | k | m | exponent u | N | price X₀ | excess ε | nominal β |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| L0 | 15,204,352 | 24,838 | 105,000 | 8 | 781,772 | 48.4 | .0491 | 1.033 |
| L1 | 3,801,088 | 1,556 | 7,690 | 6 | 10,361,440 | 52.4 | .067 | .908 |
| L2 | 2,752,512 | 101 | 670 | below | below | 56.2 | below | .710 |

Except with probability at most 2⁻²⁷¹ per row there is no list of more
than 2⁷⁷ (L0 and L1) or 2⁷⁶ (L2) distinct polynomial
tuples of degree below k, each with m chosen marks against the same
table, with distinct evaluation points on the marked support. The
table and marks may depend on the domain. No frequency or overlap
conditions beyond these hypotheses are needed.

As in [Radius](Radius.md), a separate
allowance is needed for duplicate points. The spare probability for
combining with other layers is given at the end. At current ticket prices
14 draws on L0 require 78,859 marks, 11 on L1 require 4,622, and
8 on L2 require 256.
These improvements alone leave all three draw counts unchanged.

## One choice of sublist for every trial

Write w(A) for the least fractional number of sites needed to cover
k marks on average in a nonempty sublist A. Fill sites in decreasing
order of frequency, using just the required fraction of the last site.
We have k ≤ w(A) ≤ nk/m. For L0 and L1 choose A maximizing |A|/w(A)^u. Comparing with
the whole list gives |A| ≥ 2⁷⁷(m/n)^u ≥ N.

Write P for this fractional prefix, and c for the fractional count
of prefix marks in a random label of A. Then

    E (c−k)₊ ≤ (u−1)^(u−1) k / u^u ≤ εk.

Indeed let the labels with c > k have fraction b and mean k(1+e).
When this set is nonempty its width is at most w(A)/(1+e), by scaling
the fractional prefix. Maximality gives b ≤ (1+e)^(−u). Maximize be using
this inequality. Randomly rounding the last site with its specified
probability preserves the expected excess exactly, as the integer
breakpoint k cannot be strictly between two consecutive counts.

Write y_j for frequencies in A and p=m/n. Give sites mass y_j/m
and split that mass according to P. The inside mass is a=k/m.
Some cutoff lies between the largest outside and smallest inside
frequency, allowing equality. On the positive frequencies E_* p/y ≤ 1.
These suffice for the first two layers.

## Varying the exponent on L2

On L2 write x = w(A)/k. Choose a single nonempty A maximizing
|A|/Φ(x), where

    Φ(x) = min(x⁵, 256 x⁴, 256 · 1024 x³).

Use the following parameters in the region containing x. Either row
works at a shared endpoint.

| x | u | N | ε | Bands |
|---|---:|---:|---:|---:|
| [1,4] | 5 | 2²¹ | .0820 | 8 |
| [4,256] | 5 | 2³¹ | .0820 | 38 |
| [256,1024] | 4 | 2³⁶ | .1055 | 16 |
| [1024,5000] | 3 | 2³⁶ | .1482 | 3 |

In each row, Φ is equal to the monomial of exponent u throughout the
interval. For x' ≤ x, Φ(x')/Φ(x) ≤ (x'/x)^u since that monomial
upper-bounds Φ everywhere. Thus the same excess proof applies, even
if the conditional sublist crosses several region boundaries. At lower
endpoint L we retain at least 2⁷⁶ Φ(L)/Φ(n/m) labels by comparison with
the whole list. This is at least N, as checked by exact fractions.
The split at 4 improves this estimate without changing the exponent.

The cutoff is at most 1/x, since the prefix of width kx has mass k.
Thus it suffices to cover cutoffs up to 1/L. At upper endpoint C we
also know E_* [1_inside/y] = w(A)/m ≤ aC. The second nonnegative
multiplier in the L2 bands multiplies 1_inside/y−aC. This adjustment
has nonpositive mean and lets the proof use the width information even
if the lowest frequency in the prefix is very small.

## Prefix trials

Draw t labels independently from A. Use [the ordered star count](RadiusBarrier.md)
with X = floor(X₀ U)/U, U = 2²⁴ and K = (t−1)k. For a row
[p, t, r, f, g] after its mixture weight, put z = ptf/100,
d = ptg/100 and R = r/10⁸. Give each specified pair weight

    z · 2^X / (1.51 choose(t,2)).

Since 1+(k−1)2^X/2⁶⁴ ≤ 1.51, its contribution to the normalizer
summed over pairs is at most z. For stars, allocate d to three
Bernoulli masks of rates R, (1+R)/2 and 1−10⁻⁸ in proportions
.84, .09 and .07 respectively. Discard masks of size below two.
The total normalizer is at most 1+z+d per site.

Outside P take the pair branch. Inside P one may also take a star on
all hits when there are at least two. Each star of size C sends C−1
edges from later labels to the earliest hit. The outgoing total per
label is at most its prefix count. Thus replacing the ordered rank by
the sum of C−1 costs at most X times the sum of prefix excesses.
The expected charge is at most X₀ ε kt.

For C distributed as Bin(t,y) let H = Pr(C ≥ 2) and
M = E[C 1_{C≥2}] = ty(1−(1−y)^(t−1)). The per-site pair gain is at least

    H log₂(pair weight)
      + sum_{i=2}^{min(t−1,16)} Pr(C ≥ i+1) log₂((i+1)/(i−1)).

This telescopes a lower bound on log₂ choose(C,2) when C ≥ 2.
For an inside site take the maximum with each star gain, where
u is its rate and v its proportion,

    M (X + log₂(u/(1−u))) + H (log₂(dv) + t log₂(1−u) − X).

The star choice can depend on the site since all masks are in the
same prior. Subtract n log₂(1+z+d) and XK in addition to the excess
charge. Replace repeated identities by unused labels with no marks.
Deleting a hit reduces the chosen gain by at most 83 bits. A pair
loses at most its full price plus log₂ choose(t,2). A star retaining
two or more hits loses X + log₂(u/(1−u)) at rate u. The latter
term comes from changing a hit to a miss in the mask. Raising to the
fifth power verifies the 83-bit bound for each supplied rate. A star
disappearing at size two loses at most X+log₂ d. Excess cannot
increase. Deduct 83m choose(t,2)/N in expectation.

## Trimmed trials

Use the dimension count and notation s, B, T, F, G, K from
[RadiusTrim](RadiusTrim.md). The change is to put a separate price
on selecting the support. For a row [t, t, W, q, r, ds] (the first
entry is the type tag), scale q and r by 10⁻⁸. At each site choose
the empty mask with probability 1−q, otherwise sample a Bernoulli(r)
mask conditioned to have at least two hits. Put Z = Pr(Bin(t,r) ≥ 2),
R = log₂(r/(1−r)), and β is the nominal value rounded down to units of 1/U.
The trimmed mask contains 2s+B hits, so the score including multiplicity
is at least

    c_s s + c_b B + β (T+2s) + n log₂(1−q) − (F+G)K − log₂(K+1),
    c_s = F + 2R + log₂(q/((1−q)Z)) + t log₂(1−r) − 2β,
    c_b = F + R − β.

All chosen rows have positive lower bounds for both coefficients.
The expected first and third statistics use H and M above. For B use
the second-moment proof of RadiusTrim, with overlap bounded by k
by the polynomial root count. For i previous labels take u equal to
Pr(Bin(i,y) ≥ 2). The tangent in that proof now uses

    (m u−k)² + mk u(1−u) + mn/N,    d_i = m ds[i−1]/10⁸.

Each deleted hit loses at most one unit each of s, B and T. A promoted
third hit can lose its late status, but only one late hit disappears.
The checker uses the rounded lower coefficients throughout, checking
that c_s+c_b+3β ≤ 132 for these coefficients. Deduct
132m choose(t,2)/N for repeats.

## Exact mixture check

Run `python radius_blend.py i` for i = 0, 1, 2 with
assertions enabled. The files `radius_blend.json` and `radius_blend1.json`
contain m, N, 1000 times the nominal β, and respectively 28 and 42
contiguous cutoff bands. In `radius_blend2.json` the fields are m,
1000 times the nominal β, and the four lists of cutoff bands.
Band endpoints, the nonnegative multiplier
and trial weights are in units of 10⁻⁸. For a cutoff in [l,h], allow
outside frequencies throughout (0,h] and inside frequencies throughout
[l,1] intersected with (0,1].

For each trial express the expected score lower bound as a site
expectation under E_*. A sum of per-site gains becomes m times the
expectation of the gain divided by y. For B the tangent is already
under E_*. Subtract 280 bits in each trial and divide by its own K.
Take the positive weighted sum and add the multiplier times p/y−1,
which cannot improve the mean. Compute separate interval lower bounds
outside and inside and combine in proportions 1−a and a. The least
result across the bands must be positive. Hence one of the trials has
a distinct sample with score above 280 bits.

The checker uses integers with directed rounding. Binary logarithms
are lower bounds by repeated squaring on a normalized dyadic mantissa.
For an upper bound negate the log of the reciprocal. Binomial tails
and M are monotone in y. For the pair bonus subtract upper bounds
on individual probabilities at the left endpoint from a lower bound
on H there. The tangent is concave in u, so its endpoint lower
bounds suffice. When u reaches 1−10⁻⁵ the same interval [1−10⁻⁵,1]
covers all later hit probabilities. In the star score, M/y is
increasing, so the positive term can be bounded after division by y.
For the negative term on [l,h], H/y ≤ H(h)/l if l > 0, and H/y ≤
choose(t,2) h everywhere by the union bound. Interval subdivision uses point estimates only to
choose where to refine. Every final interval contributes its bound
over the entire interval, even when it touches zero.

The fixed priors precede the choice of sublist and band. Union over
119, 216 or 385 trials respectively costs at most 385 · 2⁻²⁸⁰ < 2⁻²⁷¹
per layer. There is no charge
for the choice of table, sampled identities, cutoff, or rounding of
the prefix. This is the marked-list event only.

## Selector estimate at unchanged draw counts

Run `python radius_holdout.py --blend` for the same model and holdout
seeds as [Radius](Radius.md). The calculation uses 20 extra positions
per layer for the draw inequality, the 1600/295 accounting split and
26 windows. The respective ticket limits are 12,905,082,559,773,
10,341,660,801,498 and 12,831,459,354,304.

| Schedule | Holdout seed | Mean bytes | Mean mandatory trials | Mean total trials | p99 total trials |
|---|---:|---:|---:|---:|---:|
| Original | 769071 | 35,988.57 | 11.41 M | 28.11 M | 44.30 M |
| Original | 2950122 | 35,988.40 | 11.42 M | 28.12 M | 44.53 M |
| Combined | 769071 | 35,788.03 | 5.13 M | 24.55 M | 30.87 M |
| Combined | 2950122 | 35,786.91 | 5.13 M | 24.51 M | 30.98 M |

Averaging both holdouts gives a saving of about 201 bytes. The mean
remains about 3,019 bytes above 32 KiB. These estimates model the
selector only. They give no measured verifier time or secure replay
time, and the new prices have no packaged certificate.

## Targets for a different packing

These are hypothetical parameters for further list proofs. None of the
three bounds above transfers automatically to these new domains or
dimensions. The motivation for changing the packing is to ease the
middle-layer target, which in the original 13/10/8 schedule would require
2,354/1,556 ≈ 1.51 marks per dimension.

Run `python radius_target.py` for two alternative 13/10/8 schedules.
Use widths 16/16/14 and dimensions 21,734/1,362/101. Charge 256, 256
and 208 bytes per opened row and keep the remaining 8,232 bytes fixed.
The model assumes the same recovered last column, packing efficiency,
list caps and selector budget. It recalculates probe prices and grades.

| Case | Domains | Assumed marks | Mean bytes | p99 bytes | Below 32 KiB | Mean trials |
|---|---|---|---:|---:|---:|---:|
| Balanced | 14,155,776 / 4,980,736 / 2,490,368 | 48,902 / 3,065 / 228 | 32,630.26 | 33,123 | 75.72% | 25.50 M |
| Larger middle | 13,893,632 / 5,373,952 / 2,752,512 | 47,815 / 3,269 / 253 | 32,660.66 | 33,154 | 70.21% | 25.44 M |

Each case combines two 50,000-sample holdouts. The balanced case would
require about 2.25 marks per dimension on every layer. Even under these
assumptions the upper tail remains above the target. Neither changed
packing has been implemented or timed.
