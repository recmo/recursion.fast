# Counting each location separately

At all six 13/10/8 targets a list above the existing cap with mean
overlap at most 1.02 times the uniform value forces a large space of
polynomial stress images. This covers balanced L2, which was missing
from [RadiusStress](RadiusStress.md). It allows arbitrarily popular
individual sites. The proof uses a separate degree variable for each
location and a joint estimate of the pattern score and the number of
available test rows.

Use the random domain, distinctness on the marked support and list
model of [RadiusFlats](RadiusFlats.md). Write y_j for the fraction of
labels marking site j and p=m/n. Mean overlap is Σ y_j², counting
repetitions. Assume Σ y_j² ≤ (1+ε) n p². Except with probability at
most 432 · 2⁻²⁸⁰ over the domains, every such list above 2⁷⁷ on L0
and L1 or 2⁷⁶ on L2 forces the following sample. The column B uses
ε=.02 and B' uses the larger ε' indicated.

| Layout | Layer | n | k | m | t | B | ε' | B' |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Balanced | L0 | 14155776 | 21734 | 48902 | 934 | 2447660 | .300 | 542141 |
| Balanced | L1 | 4980736 | 1362 | 3065 | 5252 | 462296 | .170 | 80786 |
| Balanced | L2 | 2490368 | 101 | 228 | 35100 | 10753 | .027 | 2281 |
| Larger middle | L0 | 13893632 | 21734 | 47815 | 965 | 2293104 | .280 | 475993 |
| Larger middle | L1 | 5373952 | 1362 | 3269 | 4950 | 633105 | .230 | 99638 |
| Larger middle | L2 | 2752512 | 101 | 253 | 31230 | 143660 | .125 | 15149 |

Take t distinct labels in order. Discard singletons and keep only
the first ten marks per site. The conclusion holds at the generic
point of one component of the resulting scalar incidence variety
through an observed realization. Use the local planes containing
the constant and quotient vectors as in RadiusStress. For **any**
local bases and any min(T,K) test rows, the space of arrays

    P_j(U) = Σ_i λ_ij f_i(U)

from dependencies on those rows has dimension at least B (or B').
Here T is the sum of the retained occupancies beyond two, K=(t−1)k,
f_i are the anchored generic polynomials and λ are the residues.
Thus the bivariate representation at the end of RadiusFlats also
has at least this image dimension. This is a necessary condition.
It leaves open how to exclude such spaces and how to handle larger
mean overlap.

## A pattern count without a coefficient degree charge

Fix a pattern with s occupied sites and a_j+1 ≥ 2 marks at each.
Work over an algebraic closure, anchoring the first polynomial at
zero. There are K coefficient coordinates and s occupied locations.
Ignore all other locations. For 1 ≤ W < Q=2⁶⁴ put F=log₂(Q/W).
For any real D the probability that a realized point lies on **some**
component whose projection to the s locations has dimension ≤ D is
at most

    2^(F D) ∏_j (W+(k−1)a_j)/Q.                              (1)

Here and below the product includes the division by Q for each site.
If D<0 the event is empty. The bound also covers a small component
meeting a larger one at the realized point.

### Degree bookkeeping

Compactify the coefficient block in projective K-space and each
location in its own projective line. Use symbols H₀,H₁,…,H_s with
H₀^(K+1)=0 and H_j²=0 for j>0. To an irreducible affine variety assign
the multidegree of its closure, written as a polynomial in the H's.
The ambient space has polynomial 1. All coefficients are nonnegative
integers and at least one is positive. For a proper cut of block
degrees e_i, the sum of the polynomials of the resulting components
is bounded coefficientwise by the old one times Σ e_i H_i.

For clarity, these rules follow from the multigraded Hilbert polynomial.
For block dimensions N=(K,1,…,1), write the top part for a dimension-l
closure as Σ_{|b|=l} d_b z^b/b! in the block degrees z. Use
Σ d_b H^(N−b) for its multidegree. Here are details of the rules.

* The eventual polynomial exists by counting standard monomials for a
  multihomogeneous initial ideal, using inclusion and exclusion on its
  finitely many monomial generators. Its degree in each z_i is at most
  N_i. On every positive integral ray the ordinary Hilbert polynomial
  of the corresponding Segre-Veronese embedding has degree l and
  positive leading coefficient. Hence the total degree is l.
* For a nonzero multihomogeneous equation on the closure the exact
  multiplication sequence subtracts the polynomial at z−e from the
  one at z. In degree l−1 this differentiates the top part in direction
  e. A homogeneous prime filtration of the quotient adds the top
  parts of the dimension l−1 components with positive multiplicities.
  Shifts do not affect these parts, irrelevant primes contribute
  zero in large multidegrees and smaller dimensions contribute lower
  degree. Every component of a nonempty proper hypersurface cut has
  dimension l−1. For the filtration one can successively take a
  homogeneous element with maximal annihilator in the remaining
  quotient, giving a shifted prime quotient, and use Noetherianity.
* Nonnegativity and integrality follow by induction from points,
  cutting by a hyperplane of any block with b_i>0 to read off d_b
  as a coefficient of the derivative. Choose the hyperplane so the
  closure is not contained in it. The derivative rule now gives the
  asserted multiplication bound, dropping multiplicities and any
  components at infinity. Affine equations are homogenized by block.

Evaluate the reduced polynomial at H₀=1, H_j=1/W for locations and
multiply by W^s to define mass. Every component has mass at least
one. Cutting at a prescribed value of a nonconstant location costs
a factor at most 1/W in summed mass. Thus a component of projection
dimension l meets at most mass · (Q/W)^l distinct grid vectors.
Indeed if l>0 choose a nonconstant location and cut at each grid
value. Each new projection has dimension at most l−1 since it lies
in a proper slice of the irreducible projected closure. Induct,
starting with at most one vector when l=0.

For each site impose its a_j comparisons with a fixed reference.
A proper cut multiplies by at most H₀+(k−1)H_j. If an equation
already holds on a component, carry it unchanged. After evaluating
H₀=1 the same polynomial upper bound covers both operations,
coefficientwise in the remaining symbols. Since H_j²=0, all a_j
steps together cost at most 1+a_j(k−1)H_j. Total final mass is at
most ∏_j (W+a_j(k−1)). The grid count divided by Q^s proves (1).

## From pattern count to stress images

For the row's t let u₀,u₂,…,u₁₀ be the probabilities for a Bin(t,p)
count after merging 0 and 1 and capping at ten. Give an empty site
mass u₀ and each specified retained subset of size i mass u_i/binom(t,i).
Write P for the product prior. A raw occupancy c contributes g(c)
given by

    F g(0) = F g(1) = log₂ u₀,
    F g(c) = log₂[Q u_i / (binom(t,i)(W+(k−1)(i−1)))],
    i = min(c,10) for c ≥ 2.

Put S=Σ g(c). By (1) with D=S−280/F the probability of a component
of projection dimension at most D is at most P 2⁻²⁸⁰. Union over
patterns. On the good event, project the original tuples to scalar
polynomials by any separating linear combination. Every component
through this realization has projection dimension above D. On each,
separation and distinct occupied locations hold generically. Each
occupied location is algebraic over the coefficients by a nonzero
pair difference. Hence the anchored coefficient transcendence degree
d exceeds D.

As in RadiusStress, variations of dimension d are killed by the T
test rows. Any min(T,K) of them have at least d−(K−T)₊ independent
dependencies. At sites with affinely independent retained polynomials
the sum-zero residues are recovered from P_j. Independence at the
observed point persists generically. At each remaining site the loss
is at most eight, the dimension of the local test space. Write J for
the number of sites with dependent retained labels in the original
scalar sample. The image dimension therefore exceeds

    S − (K−T)₊ − 8J − 280/F.                                (2)

## Controlling popular sites and the row shortfall together

Draw t ordered slots iid from the list of size N. The full scalar
projection can be fixed before sampling. For a site of frequency y>0,
conditional on at least i hits, the first i hit labels are independent
uniform choices from its Ny marked labels. The chance the ith is in
the affine span of the previous ones is at most M_{i−2}/(Ny) by
RadiusFlats. The chance of at least i hits is at most ty/i.
Consequently

    8 E J ≤ 8nt Σ_{i=2}^{10} M_{i−2}/(i N).

This cancellation avoids a maximum-frequency assumption. The checker
replaces N by the layer cap. Repeated slots cost less than one bit
in expectation since F S ≤ 64n and 64n binom(t,2) is below that cap.
They can be assigned zero score when proving existence of a distinct
sample.

Let λ be the probability T<K. Changing one slot with all others
fixed changes T within an interval of length m, since adding the
slot to the other t−1 contributes between 0 and m. The independent
coordinate variance bound gives Var T ≤ tm²/4. By Cauchy-Schwarz
on the covariance of T with the indicator of T<K,

    E[S−(K−T)₊] ≥ E[S+λ(T−K)] − m sqrt(t λ(1−λ))/2.          (3)

Keeping the same λ in both terms matters in balanced L2. Bounding
the two site expectations separately loses too much there.

### Numerical certificate

Run `python radius_flats.py` and `python radius_multidegree.py` with
assertions enabled. There are 426 flat trials and six pattern trials.
The two overlap allowances reuse the same event. The second checker
prints n, t, excess in thousandths and the rounded-down dimension.

For λ=0,.2,.4,1 let v(c)=g(c)+λ(min(c,10)−2)₊. For r=y/p the checker
constructs a minorant

    E_{C ~ Bin(t,pr)} v(C) ≥ base + slope (r−1) − q (r−1)².

It uses directed lower values in units 2⁻²⁴ for the capped array,
including lower logarithms from radius_blend. Binomial masses through
nine are bounded from both sides at scale 10²² by repeated squaring
and successive ratios. The remainder gives a lower bound for bucket
ten. Any missing probability in an expectation receives the smallest
array value. The slope is a trial estimate of the derivative at one.
For fixed slope and q the base is checked at every multiple of 1/512
from zero through twenty. The second derivative of the expectation
minus the quadratic is bounded above by

    t(t−1)p² max(0,max Δ²v) + 2q

by twice differentiating the binomial sum, extending v constantly
past ten. Subtract this bound times the squared mesh width divided
by eight for interpolation. From twenty onward the quadratic decreases
and is at most the smallest array value.

Summing the minorant gives n(base−qε), using mean r=1 and mean
(r−1)² ≤ ε. Subtract λK and interpolate these four lower bounds
linearly since the expectation in (3) is affine in λ. On each
thousandth use the smaller endpoint and the largest square root
term, rounded up. Subtract the dependence debit and 281/F. The
positive results give the claimed distinct samples by (2).
