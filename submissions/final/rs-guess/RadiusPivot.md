# A rank test at the observed evaluation points

Use the random domains of [the 13/10/8 proposal](RadiusHarmonic.md).
Each layer draws n independent uniform points in a field of size
Q = 2⁶⁴. Distinct tuples of polynomials of degree below k over an
extension mark m agreements apiece with a common table. Require
distinct evaluation points on the union of marks. The table, tuples
and marks may depend on the draws.

The result below is a **necessary condition** for a large list.
It concerns the full incidence matrix at the observed locations.
The proof uses polynomial division, matrix rank and a finite
monomial count. The local argument works in every characteristic.
An optional [higher-order test](RadiusLocal.md) gives the same grid
bound for isolated solutions, including singular ones.
For scalar samples the [fiber argument](RadiusFiber.md) keeps every
comparison and strengthens the whole-domain dimension bounds.
The [jet counts](RadiusJetCounts.md) bound how many sites admit a comparison
vanishing to order eight or higher in the initial coverage sample.
The [sampling alternative](RadiusBalance.md) applies to arbitrary
lists and isolates a common concentration condition.

## Statement

For t distinct labels write cⱼ for the number marking site j. Put

    U = #{j : cⱼ ≥ 1},    s = #{j : cⱼ ≥ 2},
    T = Σ (cⱼ−2)₊ = tm−U−s,    K = (t−1)k.

A realization assigns each label an L-tuple of polynomials of degree
below k satisfying the marked equalities. Require distinct tuples.
Subtract the first label from all labels to anchor the system. For
each multiply hit site j compare every hit to a reference hit. Let
M be the scalar comparison matrix on the K coefficients, of rank d.

Let eⱼ be the minimum vanishing order among the nonzero comparison
polynomials at xⱼ, across all L coordinates. For each comparison take
the vector a of coefficients of Z^eⱼ in its expansion at xⱼ+Z.
At least one such vector per site is nonzero. Define W to be the
space of site scalars z for which there are anchored polynomial
corrections of degree below k whose values on every comparison are

    correction difference at xⱼ = a zⱼ.

The same zⱼ must work in every coordinate. These are linear equations.
A solution need not lift to actual changes of the locations.

Except with total probability below 2⁻²⁸³, each applicable row below
forces a sample with T ≥ K such that for **every** realization,

    dim W ≥ D.                                                (1)

The first two tables use L = 1. A scalar realization
always exists by projecting the original tuples over an infinite
extension, avoiding finitely many hyperplanes of pair collisions.

For L = 1, eliminate zⱼ using one nonzero comparison per site.
The remaining T equations on the K corrections have rank R. The
corrections satisfying them map onto W with kernel ker M, so
dim W = d−R. Even any K of the T rows must have at least D
dependencies. This discounts all freedom at fixed locations.

**Deletion test.** Any group of the indicated initial size contains
such a sample if its marks touch at most the stated number of sites.
The first row on each layer allows the entire domain. The second
uses the actual agreement target for 13/10/8 draws.

| Layer | k | m | Initial size | Union at most | Sample sizes | D |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 24,838 | 59,000 | 1,327 | 13,369,344 | 26–1,327 | 118t |
| L0 | 24,838 | 45,000 | 200 | 2,028,619 | 26–200 | 118t |
| L1 | 1,556 | 4,900 | 6,457 | 5,242,880 | 24–6,457 | 12t |
| L1 | 1,556 | 3,180 | 300 | 244,378 | 23–300 | 12t |
| L2 | 101 | 430 | 40,643 | 2,621,440 | 22–40,643 | .97t |
| L2 | 101 | 230 | 450 | 29,075 | 22–450 | .97t |

The union condition can also be checked by averaging. Write a for
the initial size and H for the union limit. For any region R, if
the mean number of marks outside R in a list of at least a labels
is at most (H−|R|)/a, take the a labels with fewest outside marks.
Their union has size at most H. The sites in the union need no
minimum hit count and can be chosen after the draws. In particular
there is no charge for guessing the region.

**Coverage test at the size targets.** In a finite list larger than 2ᵇ let yⱼ be
the fraction marking j. The additional hypothesis here is coverage,
the expected fraction of sites hit twice or more by t₀ iid labels,

    1 − Σ (1−yⱼ)^(t₀−1) (1+(t₀−1)yⱼ) / n.

| Layer | m | b | t₀ | Coverage at least | Sample size up to | D |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 45,000 | 77 | 1,180 | .761 | 1,327 | 118t |
| L1 | 3,180 | 77 | 5,690 | .761 | 6,457 | 12t |
| L2 | 230 | 76 | 36,500 | .796 | 40,643 | .97t |

Under this whole-domain hypothesis, (1) forces at least 139,240,
68,280 and 35,405 dimensions respectively. Constant frequencies m/n
give coverage above .906, .858 and .829 respectively.

**Shared changes at the same targets.** Use the same m, b and upper
sample sizes as in the preceding table. Each row has its own sample.

| Layer | L | t₀ | Coverage at least | Coverage at m/n above | D |
|---|---:|---:|---:|---:|---:|
| L0 | 4 | 1,270 | .901 | .926 | 118t |
| L1 | 3 | 6,020 | .858 | .879 | 11t |
| L2 | 2 | 37,300 | .835 | .838 | .6t |

For example, take a basis of any separating subspace of ker M of
dimension at most L, padding with zeros. With the orders fixed at
their minima over the subspace, the same W works for all its linear
combinations by linearity. When K−d ≤ L this covers the whole kernel.
A coordinate vanishing to higher order contributes zero at order eⱼ.

**Coverage on smaller regions.** Both coverage tables also apply with
the following replacement for the coverage hypothesis. Let p be the
listed coverage threshold, w = m−k and C = (p−.001)n/t₀. Suppose
every label has at most h marks outside some region of H sites.
Choose any integer a between 4 and t₀ with

    w−C−h > 0,     (w−C−h)a ≥ H+w−k.

Require a iid labels to hit at least pn a/t₀ sites twice or more
in expectation, counting the entire domain. Then the sample starts
at a or later, and D uses its actual size. The region may depend on
the list and the draws. Taking H = n, h = 0, a = t₀ recovers the
original rows.

For example, take H = n/2 with equal frequencies inside the region.
For the scalar rows allow h = ⌊m/100⌋ outside. The least eligible
a is 602, 2,937 and 18,751 respectively, and the inside contribution
alone suffices. For the shared rows the same holds with h = 0 at
626, 2,988 and 18,623. Concentrating all marks on half the sites
makes the original whole-domain thresholds impossible.

The open steps are to exclude these large spaces and cover the
remaining frequency profiles at the targets.

## 1. Count the bad grids with determinants

Fix a mask of hits on s occupied sites, each with cⱼ ≥ 2 labels.
Let M(Y) be the matrix imposing equality to a fixed reference hit
at each site, using formal locations Y₁,…,Yₛ. It has cⱼ−1 rows for
site j. Each such row depends only on Yⱼ and has degree at most k−1.
Write H(Y) for L diagonal copies of M(Y) and put hⱼ = L(k−1)(cⱼ−1).

**Grid lemma.** The number of location vectors x in the Q-ary grid
admitting a realization with dim W < D is at most

    Qᴰ ∏ⱼ (1+hⱼ).

The same proof works with any Q-element evaluation set. Fix one such
x and any witnessing coefficient column f, anchored by subtracting
the first sample polynomial. For each comparison row at site j,
the corresponding entry of H(Y)f is divisible by (Yⱼ−xⱼ)^eⱼ.
Place its quotient in column j of Bₓ(Y), with zero in all other
columns of that row. Thus

    H(Y) f = Bₓ(Y) ((Yⱼ−xⱼ)^eⱼ)ⱼ.

At Y = x the entries in column j on its comparison rows are the
components of the vectors a. The s columns are nonzero with disjoint
supports. By the definition of W, mapping z to Bₓ(x)z modulo the
image of H(x) has kernel W. Thus

    rank H(x) = Ld,      rank [H(x) | Bₓ(x)] = Ld+s−dim W.

### A polynomial for one grid point

Choose Ld independent columns of H(x). Extend them to a column basis
by adding columns of Bₓ(x) indexed by J. Exactly dim W sites are
outside J. Select rows giving an invertible square minor. Use the
same rows and columns at formal Y and call its determinant Pₓ(Y).

If rank M(y) ≤ d and Pₓ(y) ≠ 0, the selected coefficient columns
span the image of H(y). The selected B columns are independent
modulo that image. If also yⱼ = xⱼ off J, the displayed identity
forces (yⱼ−xⱼ)^eⱼ = 0 on J as well. This gives y = x in any
characteristic.

Multiply Pₓ by a univariate indicator of xⱼ at every site outside
J, using Lagrange interpolation of degree Q−1. On the grid, reduce
each of these variables modulo the monic product of its Q root
factors. The resulting polynomial is nonzero at x and vanishes at
every other grid point of coefficient rank at most d.

### Count monomials once for all ranks

For j in J, each nonzero determinant term uses one entry of the
quotient column at j. This costs degree at most k−1−eⱼ. At most
L(cⱼ−1)−1 other entries can use this variable, each of degree at most
k−1. Thus the degree in Yⱼ is strictly below hⱼ. Outside J the
degree is below Q after reduction.

Order the bad points by increasing coefficient rank. Their polynomial
evaluations form a triangular matrix with nonzero diagonal. Over a common
field the polynomials are therefore independent. More directly, each point's
vector of monomial values lies outside the span of earlier vectors,
as witnessed by its polynomial. This last argument works even if
witnesses use different extension fields, since a dependence over
the base field would persist in each extension.

Every polynomial uses only monomials counted by

    Σ_{I ⊆ [s], |I| < D} Q^|I| ∏_{j outside I} hⱼ
        ≤ Qᴰ ∏ⱼ (1+hⱼ).

This proves the lemma with no charge for the choice of minor,
orders of vanishing, exceptional coordinates, or rank.

### Keep the rank when trimming

Suppose T ≥ K and a realization violates (1). At each site protect
a pair with nonzero vector a and take one member as reference.
Changing reference acts invertibly on the comparisons and their
quotients. The protected pairs preserve every eⱼ.

Let the protected scalar rows have rank u. With these pairs alone
the allowed space of z has dimension at most u. Indeed, if z vanishes
on sites indexing a row basis, each correction vanishes on that
basis of comparisons, hence on every protected comparison. Each
protected vector a is nonzero, forcing z = 0.

Retain d−u more comparisons to span M. For any allowed z, the
correction values on all remaining comparisons are now determined,
since their rows are linear combinations of retained rows. If the
current space exceeds W, some omitted comparison must cut it strictly.
Add such comparisons until the space equals W, using at most
u−dim W further hits. Each comparison costs one extra hit, regardless
of L. We used at most d−dim W ≤ K extras. Fill to exactly K from
the T available. The retained mask still violates (1).

## 2. A prior that cancels the comparison count

Use binary logs. Divide the grid bound by Qˢ. The probability of
a bad retained mask is at most

    2^(64D) ∏ⱼ ((1+L(k−1)(cⱼ−1))/Q).

At each site independently give the empty mask mass 1−q and each
particular mask of size c ≥ 2 mass

    q (c−1) rᶜ (1−r)^(t−c) / Z,      Z = (tr)²/(1+tr).

Here 0 < q,r < 1. For X binomial with parameters t,r the normalizer
needed is E(X−1)₊ = tr−1+(1−r)ᵗ ≤ Z. Indeed (1−r)^(−t) ≥ 1+tr by
the binomial theorem. The factor c−1 cancels the occupancy cost
since 1+L(k−1)(c−1) ≤ Lk(c−1).

Sum the indicators of bad masks, weighted by the prior divided by
the probability upper bound. The expectation is at most one.
Except with probability 2⁻³⁰⁰ per trial the sum is at most 2³⁰⁰.
A violating mask supplied by §1 contributes at least 2 raised to

    n log(1−q) + A s − B K − 64D,                            (2)
    A = log(Q q (1+tr)/(Lk (1−q)t²)) + (t−2) log(1−r),
    B = log((1−r)/r).

Indeed the retained mask has 2s+K hits. This event is simultaneous
over all witnesses and retained masks.

## 3. Delete labels with the most singly hit sites

Start with a labels from the deletion table. Maintain upper bounds
u,v on U,s, initially both H = min(n,⌊(a(m−k)+k)/2⌋). At each
tested size t the checker verifies u+v ≤ tm−K, so T ≥ K. Use

    q = min(4/5, v/n),        r = min(1/2, (1+K/v)/t).

These choices use only the deterministic bound v. As v falls, fewer
sites can be occupied and the K extra hits must fit into fewer masks.
Adjusting both probabilities accounts for this change. If the sample
fails (1), (2) forces

    s ≤ (330 + 64D + BK − n log(1−q))/A.

Here A is positive and the extra thirty bits are slack. Reduce v to the
smaller of its current value and the floor of that upper bound.
If (t−2)v < K this contradicts T ≥ K since T ≤ (t−2)s.

Otherwise reduce the size to j = ⌊16t/17⌋. At each single deletion
choose a label carrying at least the average number of singly hit
sites. With i labels left this removes at least (U−s)/i sites,
while s cannot increase. Hence (U−v)/i cannot increase during the
deletions. The update is simply

    u ← ⌊(j u + (t−j)v)/t⌋.

This is the deterministic version of the [deletion identity](RadiusHarmonic.md).
It keeps the required inequality until the contradiction in each
row. The samples are nested, and the proof uses no distribution of
site frequencies.

## 4. Stop at the first square system after a

Choose a uniform ordering without replacement through t₁ = ⌈2n/w⌉.
With probability at least 1/4096 the first a labels have s ≥ Ca.
First sample a labels iid. The excess in expectation is at least
.001 na/t₀, while s ≤ am/2 and t₀m < 8n. Hence the probability of
s ≥ Ca exceeds .00025. The probability of any repeated label is at
most binom(t₁,2)/2ᵇ < .000001. Subtract it before conditioning on
distinctness. This leaves more than 1/4096, and the conditional law
is the desired uniform ordered prefix.

On those orderings stop at the first t ≥ a with T ≥ K. This occurs
by t₁ since U+s ≤ 2n. At t = a use s ≥ Ca. For t > a the preceding
prefix had T < K and union at most min(n,H+h(t−1)). Since s cannot
decrease,

    s ≥ (t−1)w+k−min(n,H+h(t−1)).

Thus s ≥ Ct through t₀ by the region inequality. From t₀ onward
use l(t) = (t−1)w+k−n, with l(t₀) ≥ Ct₀. At t = a = t₀ only
the bound Ct₀ is required.

To count distinct masks, a slot retaining at least k hits identifies
its label by interpolation on the common table. There are at least
g = (2s+K−t(k−1))/(m−k+1) such slots, since each has at most m
marks. For N labels a mask accounts for at most N^(t−g) ordered
prefixes. Suppose no sample satisfies (1).
Among fewer than 2¹⁷ stopping sizes, one t receives probability
at least 1/(4096 · 2¹⁷). Since (N)ₜ ≥ Nᵗ/2 by the collision union
bound, at least Nᵗ/2³⁰ distinct prefixes stop there. For each
prefix choose a violating mask. Allocate to the prefix
the fraction N^(g−t) of that term's weight. The multiplicity bound
ensures no term is overspent. Each allocation is at least 2 raised
to (2) plus bg in the exponent, divided by Nᵗ.

### Three endpoint checks per row

It suffices that (2) plus bg exceeds 360, giving total weight
above 2³⁰⁰. Write η = b/(m−k+1), δ = 64D/t. Throughout §4
use the same mask count as in §2 with a different prior. Keep the
empty mass 1−q and assign each particular c-subset for c ≥ 2 mass

    q (c−1) (3/t)ᶜ / 41.2.

Indeed binom(t,c) ≤ tᶜ/c! and summing (c−1)3ᶜ/c! from two gives
2 exp(3)+1 < 41.2. The same cancellation gives (2) with

    A(t) = log(9Q/(41.2 Lk t²)) + log(q/(1−q)),    B = log(t/3).

Set q/(1−q) = 4 min(t/t₀,1). Then A(t) decreases and stays positive.

For 4 ≤ t ≤ t₀ substitute s = Ct. Dropping the nonnegative kB
leaves the lower bound t F(t) − ηk with

    F(t) = C A(t) − k log(t/3) − (n/t) log(1+4t/t₀)
           + η(2C+1) − δ.

We have F(t) ≥ F(t₀) + (C+k−n/t₀) log(t₀/t). Indeed the loss
from the empty sites per unit of log(t₀/t) is at most n/t₀.
With x = 4t/t₀ the loss rate is (n/t)(ln(1+x)−x/(1+x)).
The parenthesis is at most x/4 since its derivative x/(1+x)²
is at most 1/4 and it vanishes at zero. The checker verifies
C+k > n/t₀. Multiplying the lower bound by t gives a concave
function, so check only 4 and t₀.

For t₀ < t ≤ t₁ use s = l(t). The only nonlinear term in the
score is −(2l(t)+K) log t. It is concave since 2l(t)+K is affine
with positive slope and negative intercept. At t₀ this expression
for the score is bounded below by the earlier check using Ct₀.
Only t₁ remains.

## 5. Removing every two-hit site on L0

Take N > 2⁷⁷ labels at the L0 target m = 45,000. Suppose every
frequency is in [l,u] = [.97p,1.03p], where p = m/n. Except with
additional probability below 2⁻²⁹³, some sample of 1,238 to 1,327
distinct labels has T ≥ K and, for every separating scalar realization,

    dim W₃ ≥ 4,000.                                            (3)

Here W₃ uses only sites with at least three hits. It is the projection
of W onto those sites. Given polynomial corrections there, each
discarded pair determines its own scalar by division by a nonzero
leading coefficient. Discarding the pairs leaves T unchanged. Thus
(3) forces independent changes even where local tests remain. If the
standard deviation of the number of shared marks of two iid labels
is at most 300, the same proof gives 19,000 in (3).

### A bound for each mask

Write S for the number of sites hit at least three times. Give the
empty mask mass 1/5 and a particular mask of size c ≥ 3 mass
(4/5)(c−1)379^(−c)/Zₜ, where the normalizer is

    Zₜ = (t/380−1)(380/379)ᵗ + 1 − binom(t,2)/379².

Use the grid lemma on all these sites, with no trimming. As in §2,
summing the probabilities over masks gives, simultaneously,

    dim W₃ ≥ Gₜ = (n log(1/5)−320)/64 + aₜ S − b T,
    aₜ = .442692 − h(t−1267),   h = .0000879,   b = .133845.

Indeed there are 2S+T hits. Take D = Gₜ when positive. Failure costs
at most the mask mass times 2⁻³²⁰ since b ≥ log(379)/64 and
aₜ ≤ log(4Q/(379² k Zₜ))/64. For the latter bound, Zₜ is log
concave. Its increments t((380/379)^(t−1)−1)/379² have decreasing
successive ratios, a property preserved by partial sums starting
at zero (sum the ratio inequalities against earlier terms).
Thus the line through the exact coefficients at 1267 and 1268
lies below them at all integers. The checker allows slope error
3 · 10⁻⁹ across at most 60 steps. There are only 90 sizes.

### Stopping at enough equations

Take iid labels. From i = 1238 through j = 1327 stop the first time τ
that Xₜ = T−K ≥ 0. This occurs by j since U+s ≤ 2n. We use

    Fₜ = Gₜ + λₜ Xₜ,    λₜ = .236 + d(t−1267),    d = .000138.

The extra term makes the expected change small near the crossing.
Let Dₜ be the conditional mean of Fₜ₊₁−Fₜ given the first t labels.
The following bounds are verified below. Parentheses use the optional
overlap assumption.

    (E Fᵢ + E Fⱼ)/2 > 30,900,     E |Dₜ| ≤ 375 (130),
    λᵢ E(Xᵢ)₊ < 4,950 (200).

Expand Fτ as Fᵢ plus increments multiplied by 1_{τ>t}. Each indicator
is known at t, so in expectation replace the increment by Dₜ.
Using 1_{τ>t} Dₜ ≥ (Dₜ−|Dₜ|)/2 and telescoping gives

    E Fτ ≥ (E Fᵢ + E Fⱼ − Σ E |Dₜ|)/2.

After i the overshoot is at most m−k since T increases by at most
m. Hence E Gτ ≥ E Fτ − λⱼ(m−k) − λᵢ E(Xᵢ)₊, with λⱼ(m−k) < 4,950.
Repeated labels contribute at most n binom(j,2)/N < 1 since Gτ ≤ n.
The remaining lower bound exceeds 4,000 (19,000), proving (3).

### Endpoint means and conditional changes

For a site of frequency y let Pₜ(y) be the vector of binomial
probabilities at counts 0,1,2. Write Hₜ(y) = ty−2+2P₀+P₁ for the
mean excess at that site, using subscripts on entries for counts.
Its contribution to E Fₜ apart from constants is

    fₜ(y) = aₜ(1−Σ Pₜ(y)) + (λₜ−b) Hₜ(y).

At both endpoints H is convex and f is concave. Differentiating
a binomial expectation twice gives t(t−1) times the expected second
forward difference under t−2 draws. For f the only terms are
aₜ+λₜ−b at count 1 and −aₜ at count 2, and the ratio of their
probabilities P₂/P₁ = (t−3)y/(2(1−y)) suffices. Chords between l
and u give the claimed endpoint mean and E Xᵢ < −470,000.

Given count c at time t, the expected increments of S and T at the
site are y times the indicators of c = 2 and c ≥ 2 respectively.
Thus the random part of Dₜ is a sum of site functions with values

    v = (w+2d, w+d, h+aₜ₊₁ y),    w = h−(λₜ₊₁−b)y

at 0,1,2 and zero thereafter. This uses Σ c = tm to remove the
linear part of d T. For the mean at constant frequency write

    Mₜ = n(fₜ₊₁(p)−fₜ(p)) − k(t λₜ₊₁−(t−1)λₜ).

The checker bounds M between 0 and 21 by convexity, using the
endpoints and the line through 1267 and 1268. For clarity, write Δ
for forward differences in count, with zeros beyond the vector,
and δ for forward differences in t. Since v is affine in t,

    δ² Mₜ/n = Pₜ(p) · (p² Δ²vₜ₊₂ + 2p Δδvₜ) ≥ 0.

This follows by adding one Bernoulli draw twice. The omitted
deterministic terms in the drift are affine in t. For varying
frequencies the second y derivative of δfₜ is bounded by 160 in
absolute value. The formula checked, with g = Δ(∂v/∂y), is

    t Pₜ₋₂(y) · ((t−1)Δ²v + 2(g+y Δg)).

Taylor's bound around p cancels the linear terms, giving
|E Dₜ| ≤ 21 + 80n(u−p)² < 35.

### Variance using only the root bound

Let C be the covariance matrix of the mark indicators I of one
label. For an independent copy I′, the centered overlap decomposes
into (I−E I)·(I′−E I′) and two linear terms, all orthogonal. Thus
Σ Cᵢⱼ² is at most the overlap variance, bounded by

    J = kn(l²+u²)/2 + 1    (or 300²).

Indeed distinct labels overlap at most k−1 times by root counting,
equal labels contribute m²/N < 1 to the second moment and the mean
overlap is Σ y² ≤ n(l²+u²)/2 by the chord inequality.

For any sum of local functions v of counts (possibly depending on y),
put β = Pₜ₋₁(y)·Δv and V = Var(v)−ty(1−y)β². Its variance is at most

    t m² (range β)²/4 + J max V / (l(1−l))².

To see this, expand each site function in products of standardized
mark indicators over subsets of the t draws. These form an orthonormal
basis by independence and dimension. Different subsets are orthogonal
even across sites. The singleton part for a draw is Σ β(y)(I−y),
by conditioning on that draw. Its variance is at most a quarter of
the squared interval length since each label has m marks. The other
nonconstant coefficients have squared sum V. On a common subset of
size at least two the cross-site inner product is a power of the
correlation, at most Cᵢⱼ²/(l(1−l))² in absolute value. Apply
Cauchy–Schwarz to the two coefficient vectors and sum.

Apply the bound to the displayed v for Dₜ, using E |Dₜ| ≤ √E Dₜ².
For Xᵢ use (2−c)₊ since Σ c is fixed. Then
E(Xᵢ)₊ ≤ Var Xᵢ/(4 · 470,000) by the quadratic majorant
x₊ ≤ (x+a)²/(4a) with a = −E Xᵢ. All interval estimates use
one rectangle in t,y. The probabilities at counts 0,1,2 decrease
in both arguments throughout, directly by binomial ratios.

## Reproduction and formalization

Run `python radius_pivot.py` from this directory with assertions
enabled. The [checker](radius_pivot.py) uses directed binary logs
and rational arithmetic. The 387 deletion steps and the stopping
ranges together cost 97,223 trials, below 2¹⁷. The endpoint test
requires only eighteen score evaluations. Run
`python radius_triple_sites.py` for the [additional check](radius_triple_sites.py)
in §5. It evaluates binomial probabilities at l, p and u only.

For Lean, first state the grid lemma over a finite product of
evaluation sets. Prove the degree estimate termwise in the determinant
expansion. Use the vector of monomial evaluations to prove independence
by induction on the ordered bad points. The resulting cardinality
bound is independent of the later deletion and stopping arguments.
Prove trimming separately for arbitrary linear forms grouped by
site. It needs only a nonzero protected vector at each site and
the dimension drop for a proper subspace. Apply this abstract lemma
to polynomial evaluations after proving the quotient identity.
The checker verifies scalar inequalities only. No Lean certificate or
selector parameters change.
