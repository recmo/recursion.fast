# A larger radius from conditional exponential moments

Take n = 12,582,912 independent uniform draws from a set of 2⁶⁴
distinct field elements. Put k = 24,838 and m = 76,000.
Except with probability at most 5,424 · 2⁻²⁸⁰, every common table
has at most 2⁷⁷ distinct polynomial tuples of degree below k marking
m agreements each, with distinct evaluation points on the union of
marks. The table, marks and labels may all depend on the draws.
The marked L0 radius increases from 99.36422% to **99.39601%**.

The rank argument and the pattern priors are those of
[RadiusSequential](RadiusSequential.md). We improve the lower bound
on how many late hits survive trimming. A global maximum of the same
entropy objective gives a bound on exponential moments of the fraction
of a label inside *any* set of sites. This avoids assuming that marks
on the same label are independent.

## A global maximum contracts relative entropy

Suppose there are M > 2⁷⁷ labels. Write X for a label's mark indicator
vector and w for a law on labels. Set y = E_w X and Y(w) = y/m, the
law of a uniformly chosen mark on a random label. Write E_* for
expectation under Y(w), E_U for the average over the marks of a fixed
label U, and a = k/m, p = m/n, η = .107 and N = 2²³.

Use natural logarithms. Maximize the continuous function

    F(w) = ln m − H(Y(w)) + η H(w) = E_* ln y + η H(w)

over the full closed simplex. At a maximizer, comparison with the
uniform label law gives F(w) ≥ ln p + η ln M, since site entropy
is at most ln n. On the positive support the first derivatives
along differences of coordinates vanish. Sites off the union of
these labels stay zero under such changes. Averaging the resulting
common value gives, for each positive atom x = w_U,

    F(w) = E_U ln y − η ln x ≤ ln(a+x) − η ln x.

Indeed other labels share at most k−1 marks with U by root counting.
On [1/N,1] the last expression has maximum at an endpoint, since
its derivative has the sign of (1−η)x−ηa. Both endpoints are
strictly below ln p + 77η ln 2 by the integer comparisons in
`radius_spectral.py`. Thus x < 1/N. In particular E_* y < a since
1/N < 1/m. We retain all the constraints and variance bounds of
[RadiusSpectral](RadiusSpectral.md).

For every law v on the positive support, expansion and cancellation
of the linear terms by stationarity gives

    0 ≥ F(v) − F(w) = KL(Y(v) || Y(w)) − η KL(v || w).

Hence for any real site vector z,

    ln E_w exp(E_U z) ≤ 9 ln E_* exp(z/9).

To see this take v proportional to w_U exp(E_U z). The left side is
E_{Y(v)} z − KL(v || w), at most E_{Y(v)} z − 9 KL(Y(v) || Y(w))
since 9η ≤ 1. Subtracting this last expression from the right side
gives nine times the nonnegative relative entropy of Y(v) against
the site law tilted by exp(z/9).

## Clipping a conditional random variable

Condition on i previous independent labels. Let D indicate the sites
hit at least twice and S = E_* D. For a fresh label U let X' = E_U D
be its fraction of late marks. Its conditional mean is S.
For r > 1 and λ = 9 ln r, applying the last inequality to −λD
and −λ(1−D) gives

    E exp(−λX') ≤ (1−S+S/r)⁹,
    E exp(−λ(1−X')) ≤ (S+(1−S)/r)⁹.

The conditional expectation of min(X',a) is at least each of

    aS,
    (S+a−√((S−a)²+ηS(1−S)))/2,
    a − r³ (1−S+S/r)⁹ / (eλ),
    S − r^(153/25) (S+(1−S)/r)⁹ / (eλ).

The first is the chord. The second uses Cauchy–Schwarz on |X'−a|
and the spectral variance bound. The last two use the inequality
max(x,0) ≤ exp(λx)/(eλ) on a−X' and X'−a respectively, together
with 9a ≤ 3 and 9(1−a) ≤ 153/25.

## Finite verification

`radius_moments.py` takes the maximum of valid lower bounds on each
closed interval of length 10⁻⁴. Use the left endpoint for increasing
terms and the right endpoint for decreasing ones. The second bound
is concave because the square root is convex, as seen by
η(4a(1−a)−η) > 0. Take the smaller endpoint value for that bound.
The exponential bounds use partial sums for e and the series
2 atanh(1/3) for ln 2, the directed binary logarithm for log₂ r
and an integer 25th-root comparison for r^(153/25).

For each pair of slopes in `radius_moments.json`, compute an intercept
c so c+bS−hS² lies below the interval bounds. The endpoint test
includes an extra 10⁻⁷ for the maximum gap h/(4·10⁸) above the secant,
since 0 < h ≤ 5. The intercept uses units of 10⁻⁷, b uses 10⁻⁵ and h
uses .01 in the input file.

For u = Pr[Bin(i,y) ≥ 2] we have E S = μ = E_* u. Use the corrected
square Q from RadiusSpectral with E_* Q ≥ μ² and its variance bound
for S. Thus the unconditional expected clipped fraction is at least

    E_* [c + b u − h (Q + η u(1−u)y/(1−y))].

A negative d in the trial data selects the quadratic with one-based
index −d. Zero selects the chord and positive d keeps the previous
second-moment bound. The checker uses scale P = 10⁷. The corrected
argument has magnitude at most 121 in real units. Its squared integer
fits in signed 64 bits, as do the second moment times P and the
quadratic correction with multiplier at most 500,000, since the
scaled second moment is below 14,670 P. The final weighted sums
use Python integers.

The 11 outer intervals cover [0,54 · .11] for E_* log₂(a/y).
There are 967 leaves with 5,424 trials including 3,439 using multiple
rates. With the 534 and 474 trials of [RadiusMiddle](RadiusMiddle.md)
and [RadiusIdentity](RadiusIdentity.md), including the same separate
duplicate allowances, the total failure bound is

    6,432 · 2⁻²⁸⁰ + 3 · 2⁻²⁶⁴ < 4 · 2⁻²⁶⁴.

## Selector cost

Keep 15/11/9 draws, 20 extra positions per layer, 16,568 fixed
bytes and 71,827,453 commitment permutations. The L0 ticket threshold
is 96,185,420,849,493. The minimum widths become 234/231/233 bits.
Reserve 26 windows on each ticket by moving nonce bits within its
own suffix, retaining the 256 and 128 bit totals. The modeled nonce
exhaustion probability is below 5.67 · 10⁻¹⁵ and the probability of
exceeding 28.3 million mandatory trials is below 4.53 · 10⁻⁷.

Each row averages two holdouts. The larger p99 is rounded up.

| Samples per seed | Windows | Mean bytes | Mean trials | Higher p99 trials |
|---:|---:|---:|---:|---:|
| 50,000 | 25 | 34,971.73 | 22.338 M | 27,253,366 |
| 50,000 | 26 | 34,963.16 | 23.020 M | 28,298,333 |
| 200,000 | 25 | 34,971.29 | 22.300 M | 27,252,086 |
| 200,000 | 26 | 34,961.26 | 22.980 M | 28,299,151 |

The larger 25-window holdouts save 47.50 bytes over RadiusSequential
and leave 2,203.29 bytes to 32 KiB. No sample reached the target.
At 26 windows the higher p99 has less than one thousand trials
of headroom. Holding the other layers fixed, the individual thresholds
for dropping a draw are 66,930, 3,961 and 242 marks. These are model
results only. Verifier and secure-step times have not been measured.

Run with assertions enabled in this directory.

    python radius_spectral.py --moments
    python radius_move.py --moments
    python radius_move.py --moments --extra
