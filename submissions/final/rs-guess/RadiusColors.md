# Two possible derivatives at each site

Use the [13/10/8 domains and common table](RadiusHarmonic.md).
The list bound below reaches the three target agreements under
conditions on the marks and first derivatives. Each site can have
two different derivatives, even when neither is predictable from
the other. The proof uses whichever of the **first two hits**
supplies the derivative of a later hit. On the first two layers
we may first subtract a different short polynomial from each
label's derivative.

## Statement

Locations are independent uniform draws from Q = 2⁶⁴ distinct
field elements. Each label is a distinct tuple f of polynomials
of degree below k marking m matches to one table. Require distinct
locations on the union of the marks. All choices, including the
classification below, can follow the draws.

| Layer | n | k | m | List cap | C | D |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 13,369,344 | 24,838 | 45,000 | 2⁷⁷ | 370 | .004 |
| L1 | 5,242,880 | 1,556 | 3,180 | 2⁷⁷ | 370 | .055 |
| L2 | 2,621,440 | 101 | 230 | 2⁷⁶ | 300 | 0 |

Choose an integer d ≥ 0, taking d = 0 on L2. For each label fix a
tuple u of degree below d, zero for d = 0. At each site classify
the marks into red, blue and unclassified. Within either color the
tuples f′(x)−u(x) must agree. The two values can vary by site.
Missing marks form a fourth symbol. For a uniform random label write

* p = m/n, y = .995p, yₐ = Pr[mark a] and yₐᵦ = Pr[mark both a,b].
* δ = Σₐ (y−yₐ)₊/m. This allows unused sites.
* ε is the fraction of all marks left unclassified.
* ρₐᵦ is the maximal correlation between the two site symbols, the
  largest absolute correlation of real functions of the individual
  symbols, zero if either is constant. Include the diagonal in
  R = Σₐᵦ yₐᵦ ρₐᵦ / m².

Except with probability below 2⁻³⁰⁰, every finite list satisfying

    600δ + 48ε + C R + D d ≤ 1.88                               (1)

has size at most the stated cap. For example, with yₐ ≥ .995p,
ε ≤ .005 and d = 0 the test allows R = .0044 on L0 and L1
and .0054 on L2. At R = .001 on the first two layers it even
allows d = 300 and 23 respectively under the same conditions.

This supplies a conditional case of the [no-extra-sample size
estimate](RadiusBEEP.md#conditional-selector-estimates), averaging
32,556.67 bytes with 84.14% below 32 KiB in two holdouts. An arbitrary
table has no known guarantee of (1). The R here uses four symbols,
so a bound for uncolored mark indicators alone does not suffice.
The [pair argument](RadiusPairs.md) gives a separate sufficient test
using only uncolored overlaps and the derivative classification.

## Sampling and interpolation

Write t = round(3.1/p), j = round(1.1/p), h = ⌊k/2⌋, r = .27p
and w = ⌊k/3⌋. All logs are binary. Use

    F = log(Q/(k+w)),     P = log(Q/w),
    O = log(.10 r/(1−r)), U = log(.45 r/(1−r)),
    β = log binom(m,h)/(m−h).

For each fixed d and layer, independently per site sample hits at
rate p until the second hit, then r. Collapse empty and singleton
sites into one empty record. At a second hit in the first j slots
send a fair flag bit. Each recorded later hit chooses value only
with probability .10, or value and the adjusted derivative of
the first or second hit with probability .45 each. No site colors
are sent. The probabilities are for an auxiliary counting experiment.

Use the [fresh rank test](Radius.md#1-charge-rank-only-when-a-location-is-fresh)
with both f and u as scalar variables in each slot. Subtract the first
slot from all others in both sets of variables, so K = (t−1)(k+d)
parameters suffice. Tuple solutions separately satisfy each scalar
equation. Process slots in order, and within a slot do the following.

1. Impose recorded later hits at known locations. Each supplies its
   value equation and possibly the requested derivative equation.
2. Expose flagged second hits and impose both equations against the
   first hit. Discard paths with more than k equations from steps 1–2
   in any slot. These equations increase rank by their full number.
   Holding the u variables fixed, their new f block has that rank by
   divisibility by the product of the simple and squared root factors.
3. Expose all other second hits, imposing value only. Discard if the
   pair is already identically equal on the surviving solution space.
   For rank increment a multiply the record mass by 2^(F−Pa).
   Conditional on the past, a zero increment requires a root of a
   nonzero difference polynomial. Thus the expected surviving factor
   is at most Q/(k+w) times ((k−1)/Q + w/Q), at most one.

Discard any repeated exposed location. The expected total mass
over records is at most one. Every record constructed below from
distinct labels survives, including step 3 since some coordinate
of each difference is nonzero.

## What to keep

For a fixed ordered sample keep all pairs at multiply hit sites.
At a slot with i predecessors let L count later hits, V those among L
whose color matches either of the first two hits, and H the second
hits matching the first color if i < j, zero otherwise.
Unclassified hits never supply a color match. Set

    A = min(k,L+V),    B = min(k,L+V+2H),    M = min(h,V).

Keep any M of the V matches with derivative equations. Fill the
remaining A−2M equations with distinct value-only hits from the
other L−M. This fits since A ≤ L+M, including odd k when V > h.
Use a deterministic choice of fill and of which earlier match to
name. Flag E = min(H,⌊(k−A)/2⌋) second hits. Then A+2E ≥ B−1
in the first j slots and equals B afterwards.

With s sites hit twice or more the rank reward is at least

    Fs − PK + Σ [PA + (2P−F)E].

Indeed the unflagged rank increments sum to at most K−Σ(A+2E).
Recording the later hits adds O(A−2M)+UM in logarithmic mass.
The derivative choices give binom(V,M) distinct records, worth at
least β(V−M) bits by the chord from h to m. Combining these terms
yields the slot credit

    G = (F/2+O)A + (P−F/2)B + (U−2O−β)M + βV.

All coefficients are positive. Debit (P−F/2)j for rounding E.

Let J sum i−1 over all second hits with i predecessors and let sⱼ
count those in the first j slots. Put

    e = (t−1)log(1−p) + log(1+(t−1)p),
    a = F + 2 log p + (t−2)log(1−r),    l = log((1−p)/(1−r)).
    Z = (n−s)e + as + lJ − sⱼ − PK − (P−F/2)j + Σ G
        + b [t−(n−s)/(m−k+1)].

Here b = 0 on L0 and L1. Before the last term this follows directly
by multiplying the probabilities. The i−1 misses before the second
hit are paid at 1−p instead of 1−r.

**Identity credit on L2.** Set b = 76. With the table fixed, reconstruct
the slots in order. A slot with k value sites is determined. So is
one with k later equations, since earlier slots give the derivatives
and d = 0. All other slots lost no later hits, since trimming requires
A = k. They each have at least m−k+1 singleton hits. Their number q
is visible from the record and q ≤ (n−s)/(m−k+1). For list size N,
one record represents at most N^q samples. Allocate fraction N^(−q)
of its mass to each. Relative to iid sample probability N^(−t) this
earns the last term for N > 2⁷⁶, even if the bracket is negative.
On the other layers allocation by the iid probability always suffices.

## Averaging the slot credit

Draw t iid labels with replacement for this calculation. Condition
on the current label. For a particular mark let x be the site frequency
and c the proportion of hits of the current color there, using c = 0
for an unclassified mark. Put

    fᵢ(x) = Pr[Bin(i,x) ≥ 2],   gᵢ(x) = Pr[Bin(i,x) = 1],
    v = 1−(1−c)².

The first two hitting labels have independent colors drawn from
the conditional proportions. The means per mark for L+V, L+V+2H
and V respectively are

    (1+v) fᵢ(x),     (1+v) fᵢ(x) + 2c gᵢ(x) 1[i<j],     v fᵢ(x).

They are nondecreasing in x since 1+v ≥ 2c. We give the calculation
at x = y first and charge shortfalls below y separately.

### Correlation penalty

For a fixed label consider the three counts divided by m before
clipping. The per-site variables have ranges of length at most
2, 2 and 1 respectively. At two sites their covariance is at most
ρₐᵦ times the product of their standard deviations. Indeed the
predecessor rows are independent. Expand each function of the i
symbols by successive conditional expectation differences over
the rows. Different increments are orthogonal. Given the earlier
rows, the next pair of centered increments obeys the single-row
maximal correlation inequality. Apply Cauchy–Schwarz over histories
and increments. Thus for range length z, the conditional variance
averaged over current labels is at most z²R/4.

For count fraction X of conditional mean μ and threshold q use

    E min(X,q) ≥ [min(μ,q−g)+min(μ,q+g)]/2 − Var(X)/(4g).

This follows by bounding 2|X−q| by d₀+(X−q)²/d₀ with
d₀ = max(g,|μ−q|). By concavity we may move the two minima inside
the average over the current label's marks. Use gap g = .10 on
L0 and L1 and .13 on L2, halved for M. The thresholds are k/m
for A and B and h/m for M. The total penalty divided by n is

    pt [4(P+O) + 2(U−2O−β)] R / (16g) ≤ C R.

### One function of the color proportion

Write S = fₜ(y). To bound the mean of Z/n at the baseline frequency,
use s/n = S and the following expectations for J/n and sⱼ/n.

    J/n in mean = 2(1−y)/y · Pr[Bin(t,y) ≥ 3],
    sⱼ/n in mean ≤ fⱼ(y) + j(p−y).

The first is the [second-hit identity](RadiusSlope.md#getting-the-sample-by-averaging)
and the second includes the cost of site frequencies above y.
In the slot terms replace A/m, B/m and M/m by the two-minimum
averages at the corresponding means above and V/m by v fᵢ(y).
Sum the resulting credits over i and multiply by p. Together with
the terms outside the slot sum at d = 0, this defines a concave
increasing function Φ(c). Indeed v is concave increasing and every
coefficient in G is positive.

At a site with two colors having proportions c and 1−c the mean
is c Φ(c)+(1−c) Φ(1−c). For a uniform random mark the site weights
are x/m. The checker proves a common lower bound J₀ > 1.89 by
taking chords of Φ between consecutive tenths. On each interval
the combined expression is bounded below by a quadratic. After
rescaling to [0,1] use the smallest coefficient in the basis
(1−z)², 2z(1−z), z², which sums to one. Symmetry covers the other
half of the interval. This proves an inequality at every proportion.

If an unclassified fraction u remains at the site, normalize the
other two proportions to sum to one. Concavity on scaling them
back down gives at least

    Φ(0) + (1−u)² (J₀−Φ(0)) ≥ J₀ − 2u(J₀−Φ(0)).

This includes u = 1 by direct substitution. The checker uses a
lower enclosure for Φ(0) here. Both bounds can be substituted
directly in the convex combination before expanding the square. Averaging costs at most 48ε.

### Changing the site frequency

The second-hit contribution above the empty baseline is positive
and decreases with the hit time, since l < 0 and a+(t−2)l > e.
The identity term also increases with s. By coupling Bernoulli
trials at x and y, the loss from x < y is at most
t(y−x) times a−e+b/(m−k+1) per site. The early flag count costs
at most j(x−y)₊ above fⱼ(y). Its mean excess is at most
j(p−y)+jpδ, explaining the baseline allowance.

For a current mark the change of any i predecessor bits has
probability at most i|x−y| under the same coupling, drawing colors
from the same conditional proportions. For x ≥ y the three means
only improve. For x < y each mean loses at most its range length
times i(y−x). The clipped averages are 1-Lipschitz. Under the mark
law, Σ x(y−x)₊/m ≤ yδ. Thus all frequency losses together cost at most

    p [t(a−e+b/(m−k+1)) + j + y binom(t,2)(2P+U)] δ ≤ 600δ.

Finally the extra unknown coefficients cost P(t−1)d/n ≤ D d.
There is no need to specify u or its coefficients in the record.

## Verification and exception probability

Run `python radius_colors.py` with assertions enabled. The
[checker](radius_colors.py) uses the following parameters and
outward bounds. It rounds P up because its total coefficient
before averaging is nonpositive. It rounds the other log prices
down in the original mass, before collecting terms.

| Layer | t | j | J₀ above | Frequency cost below | Color cost below | Correlation cost below |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 921 | 327 | 1.899 | 540 | 47 | 347 |
| L1 | 5,111 | 1,814 | 2.219 | 563 | 45 | 369 |
| L2 | 35,332 | 12,537 | 1.902 | 585 | 44 | 300 |

For each clipped sum there are two ranges, split at j. In either
range the unclipped term a₀ fᵢ(y)+b₀ gᵢ(y) is nondecreasing since
a₀ ≥ b₀ ≥ 0. Use the first index certified above the clipping
level or the end of the range. Below the cut, subtract any possible
overshoot at the last index times the range length. The sum through
i−1 before clipping is

    i a₀ − [a₀(1−(1−y)ⁱ)+(a₀−b₀)fᵢ(y)]/y.

This follows from the geometric sum and y gᵢ(y) = fᵢ₊₁(y)−fᵢ(y).
Thus the finite checks use endpoint powers and rational inequalities.

Under (1) the mean Z/n exceeds .01. Even on repeated samples Z/n
is below 256, since G ≤ PB+βV, Σ B ≤ (t−1)k, β < 2 and tm < 4n.
Repeated samples have probability at most binom(t,2)/N. Therefore
more than 2⁻²⁰ of iid samples are distinct with Z/n > 1/2000.
Summing the allocated masses over these samples gives more than
2^(n/2000−20) > 2³¹⁰. Markov costs 2⁻³¹⁰ per layer and d.
Condition (1) permits at most 471, 35 and 1 choices of d respectively.
Their sum is below 2¹⁰, proving the claimed joint exception.
