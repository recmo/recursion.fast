# A sampling law with a spectral bound

Use the L0 domain of [RadiusFresh](RadiusFresh.md), with n = 12,582,912
independent uniform draws from a set of 2⁶⁴ distinct field elements.
Take k = 24,838 and m = 86,000. Consider a list of M > 2⁷⁷ distinct
polynomial tuples of degree below k, each marking m agreements to one
common table. Require distinct evaluation points on the union of marks.
The table, list and marks may all depend on the domain.

## Choosing the law

Write X for the indicator vector of marks of a label drawn with law w.
Set y = E X, p = m/n, a = k/m, and give each positive-frequency site j
mass y_j/m under the site law *. Use natural logs in this section.
Put N = 2²³ and η = 101/1000. Maximize

    F(w) = Φ(w) + η H(w),
    Φ(w) = E_* ln y,    H(w) = −Σ w_i ln w_i

over probability vectors with w_i ≤ 1/N. The objective is continuous
on a compact set using 0 ln 0 = 0. For every feasible w and every
label U the mean of y over its marks satisfies

    E_U y ≤ (k−1)/m + 1/N < a.

Indeed two distinct labels can share at most k−1 marks by counting
roots of a nonzero component of their difference. Thus E_* y < a.
Also Φ ≥ ln p by convexity of x ln x. Comparing to uniform weights gives
F ≥ ln p + η ln M at the maximum.

No cap is active. On the positive support the gradient, up to a common
constant, has entries E_U ln y − η ln w_U with w-average F. If there
are capped labels, the largest gradient among them is at least this
average, since transferring mass from a capped to a positive uncapped
label cannot increase F to first order. Yet every capped gradient
is bounded above by ln a + η ln N, strictly less than ln p + η ln M
since log₂(a/p) < 54η. This comparison uses the whole objective.

For any centered function f on this support take the perturbation
w_U(1+t f_U). Both signs of small t are feasible. The second derivative
test gives

    Σ_j (E f X_j)²/y_j ≤ η m E f².

Cauchy–Schwarz against a vector v, taking f to be the centered sum of
the v values on a label, gives

    Var(Σ_j X_j v_j / m) ≤ η Var_* v.

Here we may first subtract E_* v from every entry since every label
has exactly m marks. Zero frequencies are omitted throughout.

## How many marks arrive late?

For i earlier independent draws let D_j indicate at least two hits on
site j. Write u = u_i(y) = Pr[Bin(i,y) ≥ 2], μ = E_* u, S = E_* D,
and L = Σ X_j D_j for an independent current label. Conditioning on
the earlier draws and using the variance bound gives

    E (L/m − a)² ≤ (μ−a)² + η μ(1−μ) + (1−η) Var S.

The second use of the spectral bound is

    Var S ≤ η E_* [u(1−u)y/(1−y)].

To prove this, omit deterministic coordinates and let R be the
correlation matrix of the single-label indicators. Put B diagonal
with entries √(1−y). The variance bound with Var_* v replaced by
E_* v² gives B R B ≤ η m I in positive semidefinite order. This
holds also for R raised entrywise to any positive integer power h.
Indeed taking the entrywise product with R preserves this order
(Gram vectors tensor together) and fixes the identity.

Expand D_j−u_i(y_j) in the orthonormal basis of products of
standardized indicators on subsets of the i independent draws at j.
Only nonempty subsets occur. Cross terms between sites vanish unless
the subsets agree, when the expectation is R_jl to the subset size.
For each subset apply the matrix bound to its coefficient vector
multiplied coordinatewise by y/(m√(1−y)). Sum and use that at site j
the squared coefficients sum to u(1−u). At y=1 the variance contribution
is zero. We allow the continuous upper extension, equal to 2 for i=2
and zero otherwise.

## Turning moments into a finite certificate

Partition E_* log₂(a/y) by the intervals [54 el/100, 54 eh/100]
in the data. They cover [0,54 · .11], sufficient by the two bounds
on Φ. The coefficient η stays fixed across all intervals. The initial
constraints C with E_* C ≤ 0 are

    p/y − 1,  y − a,  h − 54 eh/100,  54 el/100 − h − 10⁻⁶,
    h = log₂(a/max(y,10⁻¹⁰)).

The first counts occupied sites. Clamping loses at most 2n/(m · 10¹⁰)
in the mean by x log₂(1/x) ≤ 2 on (0,1]. Each internal node
[i,c,left,right] branches on the sign of E_* u_i − c/10⁷, appending
u_i − c/10⁷ on the left and its negative on the right.

For each i a trial specifies [d,g,index,flip] in units 10⁻⁶, 10⁻⁵,
1 and 1. Indexing starts at zero after skipping the first two
constraints. For g ≥ 0 use one of

    Q = (u−g C)²,    Q = (1−u−g C)² + 2u−1.

Both give E_* Q ≥ μ² by Jensen, since the corrected mean being squared
is at least μ or 1−μ respectively. Hence

    V = (1−η) Q + (η−2a) u + a² + η(1−η) u(1−u)y/(1−y)

has expectation at least E (L/m−a)². For d > 0 use

    E min(L,k)/m ≥ E_* [(u+a)/2 − d/4 − V/(4d)]

by bounding the absolute difference with a quadratic. A zero d
selects the alternative E_* [a u], valid because 0 ≤ L/m ≤ 1.

Each leaf contains nonnegative constraint multipliers and trials
[weight,t,W,q,r,parameters]. Use the trimmed score in
[RadiusBlend](RadiusBlend.md), with q,r in units 10⁻⁸ and β rounded
down from log₂ binom(m,k)/(m−k) to units 2⁻²⁴. Use the bounds above
for B summed over i = 1 through t−1. For s and T+2s respectively
use m times the site averages of

    u_t(y)/y,    t (1−(1−y)^(t−1)).

Replace each repeated label by an unused identity with no marks.
The pair collision probability is at most 1/N. Deduct
132 m binom(t,2)/N as in RadiusBlend. Subtract another 280 bits
and divide by (t−1)k. The checker adds the weighted lower bounds
and the constraint combination, proving strict positivity pointwise.
Taking the site average forces some distinct ordered sample to score
above 280 bits, or rules out the leaf if it has no trials. Each
fixed trial costs at most 2⁻²⁸⁰ by the trimmed pattern count.
The auxiliary law, the branch decisions and the identities require
no union bound.

The checker uses directed integer intervals, bisecting until the
lower bound is positive. Binomial zero and one probabilities use
the two-state recurrence at scale 5 · 10⁸, with the multiple-hit
tail monotone between endpoints. The variance term for i ≥ 2 uses
u y (1−y)^(i−2)(1+(i−1)y). The first interval includes every
positive frequency below 10⁻¹⁰. In the vectorized part the recurrence
numerators are at most (5 · 10⁸ + 1) · 10¹⁰. The last variance
product has an explicit overflow check. At scale 10⁷ the corrected
quantity being squared is at most 121 in magnitude, and positive
tangent denominators d are at least .03. These bounds keep the
scaled squares, moment products and sums over 899 earlier draws
within signed 64 bits. Final weighted totals use Python integers.

## Result and cost

The 2,304 leaves in `radius_spectral.json.gz` use 13,609 trials.
Except with probability at most 13,609 · 2⁻²⁸⁰ the marked list size
is at most 2⁷⁷. Combining with [RadiusMove](RadiusMove.md) for L1
and [RadiusIdentity](RadiusIdentity.md) for L2 costs 14,553 trials.
With three separate allowances of 2⁻²⁶⁴ for repeated evaluations,
the total stays below 4 · 2⁻²⁶⁴.

The L0 marked decoding radius rises from 99.29984% to 99.31653%.
Keep 15/11/9 draws, 20 extra positions per layer, 16,568 fixed bytes
and 71,827,453 commitment permutations. The L0 ticket threshold
is 15,067,307,626,519. The model puts the probability of exceeding
28.3 million mandatory trials below .00001812 and the nonce
exhaustion probability below 1.47 · 10⁻³⁵. With the other two layers
fixed, dropping to 14 draws on L0 still requires 66,771 marks.

Use the same training and independent holdouts as RadiusIdentity.
Each row averages two seeds and gives the larger p99.

| Samples per seed | Windows | Mean bytes | Mean trials | Higher p99 trials |
|---:|---:|---:|---:|---:|
| 50,000 | 25 | 35,119.05 | 22.637 M | 27.261 M |
| 50,000 | 26 | 35,108.58 | 23.350 M | 28.305 M |
| 200,000 | 25 | 35,119.41 | 22.614 M | 27.260 M |
| 200,000 | 26 | 35,108.37 | 23.316 M | 28.306 M |

At 25 windows the smaller holdouts save 37.00 bytes on average
against RadiusIdentity, leaving 2,351.05 bytes to 32 KiB.
The 26-window p99 exceeds the 28.3 M workload reference. No holdout
reached the size target. This is a paper result with a numerical
certificate and selector model. Neither verifier time nor secure
replay time has been measured for this configuration.

Run with assertions enabled in this directory.

    python radius_spectral.py
    python radius_move.py --spectral
    python radius_move.py --spectral --extra
