# Two rates and a thinning argument at 67,322 marks

Take the L0 model of [RadiusClosure](RadiusClosure.md) with
n = 12,582,912, k = 24,838, m = 67,322. Draw independent uniform
elements of the field of size 2⁶⁴. Use distinct locations on the union
of all marks. Suppose more than 2⁷⁷ distinct polynomial tuples of
degree below k each mark m agreements with a common table. Use any
maximizer of the [entropy objective](RadiusMoments.md) on this list
with η = .116. Write y for a site's marking probability and give
each positive site mass y/m under the star law. The endpoint tests
give label atom mass below 1/N with N = 2²³.

Except on one event of probability at most 287 · 2⁻²⁸⁰, **none of
the following rows is possible**. Select a set of frequent sites
whose y values are in the indicated range and whose total star mass
is in the first column. All sites outside that set must be in the
second frequency range, with exceptions allowed up to the last
column, measured by the sum of y over the exceptions. All selections
can follow the draws. There is no per-label balance hypothesis.

| Frequent mass | Frequent y | Other y | Margin in bits before exceptions | Exceptions up to |
|---|---|---|---:|---:|
| .750–.770 | .027–.034 | .00105–.00160 | 6,758,904 | 558 |
| .770–.780 | .027–.034 | .00105–.00160 | 4,968,303 | 410 |
| .780–.790 | .027–.034 | .00105–.00160 | 1,023,789 | 83 |
| .790–.800 | .028–.033 | .00110–.00150 | 368,115 | 29 |
| .800–.804 | .029–.033 | .00115–.00150 | 1,955,292 | 158 |
| .804–.807 | .030–.031 | .00120–.00145 | 3,986,175 | 322 |
| .805–.810 | .032–.033 | .00120–.00145 | 3,765,741 | 304 |

For example the fifth row handles mass .80218 at y near .030413
and the rest near .0012323, a difficult profile for the single-rate
test. The rows leave the unrestricted 14-draw target open.

## One experiment for all choices

Sample t = 1,363 slots. Use the sequential rank and shortening proof
of RadiusClosure with W = 1,683, prices F rounded down and P rounded
up as there. Use base-two logs throughout, rounded down in units
2⁻²⁴ unless otherwise specified. At each site independently choose
one of three descriptions.

* Leave empty with probability .429.
* With probability .141 sample Bernoulli hits at f = .020 until
  the second hit, aborting if there are fewer than two.
  Only these sites participate in the adaptive late decisions
  of RadiusClosure, with rate r = .00969 after the second hit.
* With probability .430 choose a uniform unordered pair of slots.

In the lower bound use the second description at multiply hit
frequent sites. At every other multiply hit site of occupancy C
retain **any** of its binom(C,2) pairs. The full experiment already
includes the choices of site types and pairs. Each choice gives
distinct paths. Varying the pairs has no effect on which sites are
eligible for adaptive late decisions. The lower bound there is
uniform over the previous coefficient space. Thus all these
multiplicities may be used together. The 286 auxiliary trials are
shared, and Markov costs one further trial for this prior.

Let A and B be sums over slots of the numbers of marks on frequent
sites with at least one and at least two previous hits respectively,
each count clipped at k before summing. The forced rank calculation
may include other pairs as well. Dropping their contribution to A
weakens the bound since P−F is positive. Write

    c_f = log(1−f), c_r = log(1−r),
    a₀ = F + log(141/429) + 2 log f,
    a₁ = F + log(430/(429 binom(t,2))),
    c_B = F + log(r/(1−r)) − β, c_A = P−F.

Use the directed chord β from RadiusClosure at m,W,r (about 2.684).
The lower score for a distinct sample starts at

    n log(.429) − P(t−1)k − 6t + c_B B + c_A A.

For each multiply hit frequent site with second hit in position J
(one-based) add

    a₀ + (J−2)c_f + (t−J)c_r + β(C−2).

For each other multiply hit site add a₁ + log binom(C,2), using
the exact log here. These are precisely the first-pair cost, the
late zero-bit cost and the trimming multiplicity after moving the
clipped coefficient into c_B. On the good event the score is at
most 280. For iid samples replace repeated labels with unused labels
carrying no marks. Deleting a mark costs at most c_A+c_B from the
clips. If a frequent pair disappears it costs at most a₀, otherwise
moving the second hit later costs at most t(c_r−c_f) plus β for
the lost late hit. A pair-only site loses at most a₁+2 by the
ratio of consecutive binomials for C≥3. The checker verifies a
combined bound of 160. Deduct 160 m binom(t,2)/N in expectation.

## A clipping bound from the lower endpoints alone

Let x be the lower mass endpoint and l the lower frequent y.
For i previous slots let u(y) be the binomial tail for at least one
or at least two hits. Let D_j be the corresponding indicator. With
actual frequent mass X ≥ x, replace D_j at frequent sites by

    V_j = D_j (x/X) u(l)/u(y_j)

and set V_j = 0 elsewhere. Skip the identically zero case. These
fractional indicators can only decrease the clipped count. Their
conditional star mean S has expectation μ = x u(l). The covariance
calculation of [RadiusSpectral](RadiusSpectral.md) applies with each
coefficient multiplied by the same factor as D_j. It gives

    Var S ≤ η x u(l)(1−u(l)) l/(1−l) = e.

Indeed y(1−u(y))/((1−y)u(y)) is decreasing in y in the weak sense.
With z=y/(1−y) this ratio is z divided by (1+z)^i−1 for one hit.
For two hits it is

    (1+iz) / [Σ_{j=2}^i binom(i,j) z^(j−1)].

Dividing each denominator term by the numerator gives an increasing
function. Substitution and x²/X ≤ x prove the claim.

The same calculation works simultaneously on disjoint frequent
groups with lower endpoints (x_b,l_b). In the covariance proof use
one vector containing all thinned weights, so off-diagonal terms
between groups are already covered by the matrix inequality. Use

    μ = Σ_b x_b u(l_b),
    e = η Σ_b x_b u(l_b)(1−u(l_b)) l_b/(1−l_b).

This permits a lower histogram for the frequent sites. The clipping
bound applies once to the pooled variable. Summing separately
clipped counts would count the same k dimensions more than once.
The numerical rows here use a single group.

The conditional bounds of RadiusMoments apply to V in [0,1] since
V² ≤ V and the exponential lies below its secant on [0,1].
Use moment order eight, 8η ≤ 1 and upper exponents 2.96 and 5.05.
For a=k/m take the maximum of aμ, the second-moment bound

    (μ+a−√((μ−a)²+ημ(1−μ)+(1−η)e))/2

and all the quadratic bounds c+bμ−h(μ²+e). Each is concave in μ
for fixed e, so use the smaller endpoint value for **each** before
taking the maximum. Sum and multiply by m to bound B and A.

## Remaining site expectations

For a frequent site let H = Pr[C≥2]. Extend the Bernoulli process
past t. Its second arrival has mean 2/y, so E[(t−J)₊] ≥ t−2/y
and E[(J−2) 1_{J≤t}] ≤ 2/y−2. The expected number of late hits
is y E[(t−J)₊]. Since c_r+βy is positive, the expected site term
divided by y is bounded below by

    βt + (a₀−2β−2c_f+t c_r)/y + 2(c_f−c_r)/y² − a₀(1−H)/y.

The quadratic in 1/y is concave. Use its smaller endpoint and
bound the subtracted term at l. For other sites divide the expected
pair term by y, counting multiplicity only at occupancies 3 through
19. On each interval of width 10⁻⁶ use its left endpoint for H
and powers of y, its right for 1/y and powers of 1−y. Exceptions
still give a nonnegative contribution. Combine these two minima
using the worse mass endpoint and multiply by m. Each unit of
exceptional mass in the table costs at most the second minimum.

Run `python radius_zones.py` with assertions enabled. The last seven
lines give the row, the rounded-down margin over 280 after repeats,
and the floor of that margin divided by the exceptional cost per
unit. The table reserves one extra unit for strict positivity.
In units 10⁻⁹ the zero-hit recurrence rounds down at each step,
losing at most i units by induction. For the one-hit term the
additional error is at most i²y+1 units. The checker uses these
allowances in both tails and reuses the quadratic slopes of the
72,000 proof, recomputing all intercepts for this size and η.
