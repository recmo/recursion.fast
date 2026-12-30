# List bounds by ordering the roots

Use the random sites, common table and marks of
[the 13/10/8 proposal](RadiusHarmonic.md). The affine rank of labels
is the dimension of their coefficient differences from one label.
Except with probability below 2⁻²⁸¹ in total, every affine subspace
of dimension at most R contains at most M distinct labels with m
marks each. The subspace, table and marks can follow the draws.

| Layer | m | R | M | Protocol cap |
|---|---:|---:|---:|---:|
| L0 | 45,000 | 21 | 127,233,681,519,279,698,043,934 | 2⁷⁷ |
| L1 | 3,180 | 19 | 11,588,382,298,065,181,027,603 | 2⁷⁷ |
| L2 | 230 | 9 | 3,169,381,446,000,000,000,000 | 2⁷⁶ |

The same event gives the following ranks at
[larger list caps](RadiusBEEP.md). Each entry is (maximum rank, cap in bits).

| Additional initial samples | L0 | L1 | L2 |
|---|---:|---:|---:|
| 1/0/1 | (28, 112) | (21, 83) | (12, 116) |
| 1/1/1 | (27, 106) | (26, 110) | (11, 110) |
| 0/0/2 | (21, 77) | (19, 77) | (15, 156) |

These bounds apply to every flat at once.

There is no frequency assumption here. For the whole-domain scalar
coverage rows of [the rank test](RadiusPivot.md), the samples witnessing
that test can additionally be required to have affine rank at least
**216, 285, 26** respectively, in every separating scalar realization.
Their correction spaces must have rational rank at least **6, 45, 351**.
The rank test has its own exceptional event. Section 5 also bounds
lists of arbitrary rank under restrictions on coefficients or common
roots. The unrestricted list problem remains open.

It suffices to bound finite scalar lists over arbitrary extensions.
A linear projection of tuples over an infinite extension can preserve
distinctness by avoiding finitely many hyperplanes. It keeps all marks
and cannot increase affine rank.

## 1. An elementary count for nonlinear parameters

For s independent uniform draws xⱼ from a field set of size Q,
consider equations gⱼ(xⱼ,θ) = 0 with D shared parameters θ. Use
fixed polynomials over the base field of degree below k in the first
argument and total degree at most b ≥ 1 in the parameters. Require
each specialized gⱼ(·,θ) to be nonzero. For 0 < W < Q the probability
of a solution, even over an extension, is at most

    ((k+W)/Q)ˢ (bQ/W)ᴰ.                                       (1)

For each good grid point x choose one witness θₓ. Order the Q field
elements independently at each coordinate. Retain x when every xⱼ
is the first root for its witness in that order. Write aⱼ(x) for
the number of elements preceding xⱼ and a(x) for their sum. Form

    Pₓ(θ) = ∏ⱼ ∏_{y preceding xⱼ} gⱼ(y,θ).

It has degree at most b a(x) and does not vanish at θₓ. It vanishes
at θᵤ for every other retained u with a(u) ≤ a(x), since some uⱼ
precedes xⱼ. Consequently the Pₓ are independent. In a dependence
evaluate at the witness with least a among nonzero coefficients.
This works even if the witnesses lie in different extensions.

Set z = 1−W/(bQ). For each integer d the number with b a(x) ≤ d
is at most the number of D-variable monomials of degree at most d.
Matching in increasing degree and summing geometric series gives

    Σ_retained z^(b a(x)) ≤ (1−z)^(−D).

Only monomials through degree bs(Q−1) are needed, so finite geometric
sums suffice. In each coordinate flag each element independently with
probability 1−zᵇ. Conditional on the order, the probability of no flag
before xⱼ is z^(b aⱼ(x)). Together with the first-root condition this
means xⱼ is first among roots and flags. The union contains xⱼ and
has expected size at most k+Q(1−zᵇ) ≤ k+W. Its expected reciprocal
is at least 1/(k+W). Independence across coordinates now gives an
expected contribution of at least (k+W)^(−s) per good point.
Divide the resulting count by Qˢ to prove (1).

## 2. Turning common roots into a smaller coefficient space

Use binary logs, W = ⌊k/4⌋ and P = log(2Q/W). At rank one use
M₁ = ⌈(n−k+1)/(m−k+1)⌉. On a line the sites where two members agree
with the table are common to all. There are at most k−1 such sites.
If there are h, all other marks are disjoint, giving at most
(n−h)/(m−h) labels.

For ranks r = 2,…,R let Mᵣ = ⌈a Mᵣ₋₁⌉. Take T equal to the smaller
of Mᵣ and 2¹⁶ on L0 and L1, or Mᵣ and 2¹⁷ on L2. Use the following
parameters, all with r < L < T.

* L0 uses L = ⌈3.5r⌉ and a = max(3.5, r(.96+.006r)).
* L1 uses L = ⌈2.7r⌉ and a = max((10+r)/4, r(.95+.022r)).
* L2 uses these rows in rank order.

| r | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| L | 4 | 7 | 9 | 14 | 64 | 256 | 600 | 1400 |
| a | 5 | 8 | 18 | 70 | 330 | 1050 | 2250 | 4000 |

| r | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|
| L | 2400 | 4000 | 6100 | 8600 | 12000 | 15000 |
| a | 6200 | 9000 | 11500 | 14000 | 17000 | 18900 |

Suppose more than Mᵣ scalar labels lie in an r-flat. By induction
they span it. Remove the h sites in the marked union at which the whole
flat agrees with the table. Subtract a member and divide differences
by the product of those h distinct root factors. This preserves affine
rank and leaves degree below k−h, so h ≤ k−r. Keep w = m−h marks per
label off the removed sites, discarding any extras. Each remaining
marked site cuts a proper affine hyperplane, so its frequency is at
most 1/a by induction.

### Ordering a sample before describing its pairs

For t > L sampled labels, anchor the first at zero. Put r further
labels spanning the differences in the next r slots. If the sample
has smaller rank, pad this group with arbitrary remaining labels.
The first r differences are arbitrary polynomials of degree below k−h.
Only the remaining t−1−r differences need r scalar coordinates each.
Every pair comparison is quadratic in at most

    r(k−h) + r(t−1−r) = r(k−h−r) + r(t−1)

parameters. At the witnessing assignment every difference polynomial
is nonzero. Apply (1) with b = 2 and degree bound k. The test uses
the quotients directly and never needs to know which roots were removed.

The mask describes pairs of **slots**. Every sample can choose its own
ordering before producing a mask. Only the number of sites hit twice
or more enters the bound, and this number is invariant under reordering.
Thus a fixed parameterization with spanning slots first covers every
sample. No union over changes of basis or permutations is needed.

## 3. One inequality per rank

Partition L < t ≤ T into doubling intervals l < t ≤ u with
u = min(2l,T), starting at l = L. On each interval set

    D = ⌈n l²/(2r(k+l))⌉,     G = log(Q/((k+W)D)).

Give each site weight one for no test and 1/D per pair. Normalize
by Zₜ = 1+binom(t,2)/D. At fixed r,h,t sum the indicators of solvable
masks times their prior divided by (1). The expected sum is at most
one. Markov at 2³¹⁷ and one mask per sample, choosing a pair at every
multiply hit site, give the following bound on the mean number Sₜ of
such sites for uniform t-subsets.

    G Sₜ ≤ 317 + P r(k−h−r) + P r(t−1) + n log Zₜ.

Write Uₜ for the mean union size. Divide by t(t−1) and sum over
each interval. By the [deletion identity](RadiusHarmonic.md#1-count-pairs-by-deleting-one-label)
the left side telescopes to G(U_l/l − U_u/u). Bound the sum of
1/t by ln(u/l) and use ln(1+x) ≤ x for the normalizer. This choice
of D keeps the normalizer charge below r(k+l)/(l ln 2) while giving
more credit to pairs in small samples.

For a site of frequency y the chance of missing it in L draws without
replacement is at most (1−y)ᴸ. On [0,1/a] the chord of 1−(1−y)ᴸ
gives U_L/L ≥ cw with c = a(1−(1−1/a)ᴸ)/L. Since U_T ≤ n, a
contradiction follows from the single inequality

    c(m−h) > n/T + Σ_{l,u} [
        (317 + P r(k−h−r))(1/l−1/u)
        + P r ln(u/l) + n(u−l)/(2D ln 2)
    ] / G.

The division by G is inside the sum. Both sides are affine in h.
The checker verifies a margin above .02 at h = 0 and h = k−r,
rounding (1−1/a)ᴸ up to a multiple of 2⁻⁶⁴. All layers use the same rank inequality.

## 4. Rank on the same samples as the motion test

Take t equal to the starting size t₀ of each whole-domain scalar
coverage row. The proof in §4 of [RadiusPivot](RadiusPivot.md)
selects successful orderings with at least cn multiply hit sites
in the initial prefix, for c = .760, .760, .795 respectively.
Consider the k by t matrix of coefficients in any separating scalar
realization. Even if changing e arbitrary entries can bring its
columns into an affine r-flat, it must satisfy

    cn log(4Q/((k+W) binom(t,2))) − n log 5
      ≤ P (r(k+t−1−r)+e) + log binom(kt,e) + 370.

Take r ≤ min(k,t−1). Order the edited columns with spanning slots
first, carrying the original columns and edit support through the
same permutation. Parameterize the edited
columns after anchoring the first as in §2. Add back e free scalars
on the support to represent the original columns up to a common
translation. The original columns must agree at the required sites
and be distinct. Both requirements survive translation, so (1)
applies even when edited columns coincide. Give the empty mask mass
1/5, spread mass 4/5 uniformly over the pairs, and average uniformly
over the supports. Markov at 2³⁷⁰ proves the inequality. There are
at most 2⁶⁰ choices of (r,e) per layer with 0 ≤ r ≤ min(k,t−1) and 0 ≤ e ≤ kt.

At e = 0 this gives the stated ranks by testing one less than each
claimed minimum. The same inequality also
bounds how many coefficients must change to reach smaller ranks.

| Layer | Rank at most | Required coefficient changes, strictly more than |
|---|---:|---:|
| L0 | 100 | 2,600,000 |
| L1 | 130 | 900,000 |
| L2 | 12 | 430,000 |

Use log binom(kt,e) ≤ e log(2.72 kt/e) for the table. Fewer changes
can be padded with zero corrections. Any edits on the full stopped
sample restrict to the prefix with at most as many changes. Thus
these bounds hold together with the motion test on the same sample.

### Rational rank of the corrections

On these same samples fix a separating scalar realization f. Let H
be its space of anchored polynomial corrections and A its dimension
over the coefficient field E. Write r for the dimension of its span
over E(X). This rank measures how many independent polynomial columns
are needed even with rational multipliers. The strengthened motion
bound and the following degree count give

| Layer | A at least | r at least | Sum of basis degrees if r is minimal |
|---|---:|---:|---:|
| L0 | 139,241 | 6 | 4,577 to 9,787 |
| L1 | 68,281 | 45 | 291 to 1,739 |
| L2 | 35,406 | 351 | 0 to 45 |

Here minimal means equality in the third column. In particular at
rank 351 on L2 at least 306 independent corrections must be constant.
At rank 44 on L1 the dimension bound alone would allow degree sum
at most 183. The degree count excludes that case.

Indeed H contains f in the kernel of the map onto motions, so
A ≥ 1 + dim W. Construct columns uⱼ in increasing degree. At each
degree d < k the possible coefficients of Xᵈ of corrections of
degree at most d form a subspace. These spaces increase since
multiplication by X preserves the local linear conditions. Extend
the preceding coefficient basis and take one lift for each new
vector. If dⱼ is the degree of the lift uⱼ, all Xⁱuⱼ with
0 ≤ i < k−dⱼ form a basis of H by eliminating leading terms.
Independence of the leading vectors also gives independence over
E(X) by clearing denominators. Thus there are r lifts and

    J = Σ dⱼ = rk−A,             f = Σ Pⱼ uⱼ,   deg Pⱼ < k−dⱼ.

On the prefix of length t the latter expression involves at most
rk−J parameters for the multipliers and (t−1)(J+r) for the lifts.
Only the prefix coordinates of each lift are needed. Every pair
comparison has parameter degree two and X-degree below k. Use the
same pair count as above with 310 in place of 370, assigning a
prior 2^(−r) k^(−r) to each ordered degree sequence of length r ≥ 1.
Their total mass is at most one. This proves

    cn log(4Q/((k+W) binom(t,2))) − n log 5
      ≤ P (r(k+t−1)+(t−2)J) + r log(2k) + 310.

Substituting J ≤ rk−1−dim W gives an increasing affine upper bound
in r. Test just the preceding integer for L0 and L1. On L2 use
A ≤ rk directly. At equality in the rank bound the same inequality
gives the lower endpoints for J, rounding down for slack. These
constraints do not assume any short corrections in advance.

## 5. Three list bounds without a rank restriction

Let F be any degree-below-k polynomial. Each column below bounds a
different kind of concentration around F. The centers, supports,
generators and roots can all follow the draws. No condition on mark
frequencies or affine rank is needed.

| Layer | List size at least T | Nonzero coefficients above | Cyclic shifts above | List size at least T′ | Mean common degree below |
|---|---:|---:|---:|---:|---:|
| L0 | 5,950 | 2,200 | 330 | 12,950 | 24,342 |
| L1 | 32,980 | 120 | 23 | 63,360 | 1,525 |
| L2 | 227,960 | 6 | 1 | 400,220 | 99 |

* For at least T labels the mean number of nonzero coefficients of
  f−F is strictly above the first bound.
* Fix any generator A of degree below k. Express each f−F as a
  combination of cyclic shifts of A’s coefficient vector, that is,
  of Xⁱ A modulo Xᵏ−1 for 0 ≤ i < k. If all are expressible, the
  mean number of shifts used is strictly above the second bound.
* For at least T′ labels and **any** polynomial B of degree k,
  the mean degree of gcd(B,f−F) is strictly below h = ⌈.98k⌉.
  This counts multiplicities. In particular at any k distinct
  points with arbitrary prescribed values, interpolate F there and
  take B to be their root polynomial. These points need not occur
  in the domain.

The scalar claims apply to tuples by separating projection, counting
coefficient positions with a nonzero tuple, combinations with scalar
weights, or common factors across all lanes. Projection can only
reduce the required support or increase the common degree.

### Dense coefficients and edits

In characteristic two, fix a library of up to 2⁶⁴ polynomial bases
through degree k−1 before the draws. Include the monomial basis.
For example one may take all bases of powers of X−a with a in the
draw field. Select any one basis for the entire list after the draws.
The coefficient bound above holds in that basis. Moreover it holds
in the following form even for dense vectors.

For each label change eᵢ entries of the coefficient vector of f−F
arbitrarily. Let rᵢ be the dimension over the binary field of the
span of its **entries** after the changes. Each label can have its
own span. For lists of size at least T the mean of

    2 log(k+1) + log binom(k,eᵢ) + k rᵢ + (eᵢ+rᵢ) log(Q/W)

is strictly above J in the table. The other columns give strict
lower bounds on the mean rᵢ without changes and with the stated
mean edit allowance.

| Layer | J | No edits | Mean edits at most | After edits |
|---|---:|---:|---:|---:|
| L0 | 129,000 | 5.18 | 1,000 | 2.87 |
| L1 | 7,400 | 4.57 | 50 | 2.66 |
| L2 | 403 | 2.42 | 3 | 1.21 |

Indeed use concavity of the linearly interpolated log binomial and
its monotonicity up to k/2. Editing every nonzero entry to zero
recovers the sparsity claim. For tuples the entries are vectors
and separating scalar projection is binary linear, so it cannot
increase their binary rank. Thus at most T−1 labels can each have
binary rank at most 5, 4 or 2 respectively about any one center.
This condition does not bound the affine dimension by those numbers.

### Counting the shared and individual parameters

For coefficients choose a basis uniformly from the library once.
At each slot choose eᵢ and rᵢ independently and uniformly from
0 through k, then a uniform support of size eᵢ and k rᵢ uniform
bits. They express the edited entries as binary combinations of
rᵢ free scalars. Add back one free correction per edited position.
Every pair equation is linear in all these scalars together.
The translation F cancels. Applying (1) with b = 1 charges the
displayed expression per slot including the description. This
also proves the original sparsity case in arbitrary characteristic
by taking rᵢ = 0. For a finite list in a larger extension the
basis polynomials need only be defined over a common extension,
since the monomial count in §1 works over that field.

For shifts and divisors use the two-group version of (1). For
degrees at most b₀,b₁ in separate groups of D₀,D₁ parameters
replace (bQ/W)ᴰ by

    (2b₀ Q/W)^D₀ (2b₁ Q/W)^D₁.

Indeed take zᵢ = 1−W/(2bᵢQ). A product with a(x) ≤ j has degree
at most bᵢj in group i. Match these independent polynomials to
distinct monomials in the nested boxes of these degrees, in increasing
order of a(x). The monomial weights ∏ zᵢ^(degree in group i) are at
least (∏ zᵢ^bᵢ)^a(x). In the flag argument use probability
1−∏ zᵢ^bᵢ ≤ W/Q. This proves the claimed price.

Suppose one of the bounds fails for a finite list at least as large
as indicated. For coefficients and shifts set h = 0.
In the divisor case split B over an extension and choose for each
label a subset of its indexed roots whose product of linear factors
divides f−F. Reduce subset sizes as necessary to have mean exactly
h. Keep m minus the subset size marks per label, discarding any marks
at the selected roots first. This is possible by distinctness. In all
three cases the mean remaining count is w = m−h.

For shifts let eᵢ denote the support size with mean at most the
table threshold e. For divisors take k minus the selected root count
with mean e = k−h.
In these two cases choose eᵢ uniformly from 0 through k and a uniform
support of that size (the complement of the selected roots in the
last case). For uniform samples from the list, the mean negative log prior per
slot is at most

    B₀ = log(k+1) + log binom(k,e),

by concavity of log binom(k,·) and monotonicity up to k/2. F cancels
from comparisons. The individual parameters are eᵢ coefficients,
either in the chosen support or in the quotient by the selected
root product. Thus every comparison has degree at most one in all
individual parameters together. In the last two cases also use k
shared parameters, the generator coefficients in the shift
case or the roots of B in the divisor case. Their respective degrees
are at most one and k. Denote the fixed and mean slot costs by C,J.

| Case | L | C | J |
|---|---:|---|---|
| Coefficients | 1 | 310 + 64 | J from the binary rank table |
| Shifts | 3 | 310 + k log(2Q/W) | B₀ + e log(2Q/W) |
| Divisors | 15 | 310 + k log(2kQ/W) | B₀ + e log(2Q/W) |

### Pair intersections control the starting union

Set d = ⌈2n/w⌉, use sample sizes through 10d (T or T′), and take W
as in §2 with G = log(Q/((k+W)d²)). The pair prior with D = d²
and log averaging give

    G Sₜ ≤ C + t J + n log Zₜ.

Here the mask includes the slot descriptions. Charge each description
using its actual dimension before averaging, so variable support sizes
cause no extra union bound.

For two independent uniform labels, the mean intersection of the
remaining marks is at most ρw, where

    ρw = k−1 + (m−k+1)/(10d) − h²/k.

Indeed for different labels each common retained site is a root of
their difference. The intersection of the selected root indices
contributes further roots with multiplicity, disjoint from these
sites. For identical labels the two intersection sizes sum to m.
The expected root-index intersection is at least h²/k by Cauchy–Schwarz.

Weight sites by their remaining frequency y divided by w. Their
mean y is at most ρ. As in §3 the mean union per slot at size L is
at least w times the weighted mean of

    φ(y) = (1 + (1−y) + … + (1−y)^(L−1))/L.

This polynomial is convex and decreasing, giving U_L/L ≥ w φ(ρ).
Summing as in §3 now contradicts the checked inequality

    G(w φ(ρ) − n/(10d)) > C/L + J ln((20d−1)/(2L−1)) + 3n/(d ln 2).

Run [radius_order.py](radius_order.py) with assertions enabled.
The 66 induction steps check two endpoints each. Section 5 adds nine
scalar inequalities. Counting all h and t, the two prefix tests per
layer and the §5 tests costs 42,738,934,865 units of 2⁻³¹⁷, below
2³⁶ units. The prefix and §5 tests use 128 units per 2⁻³¹⁰.
For formalization (1) only needs finite orders, evaluation of
multivariate polynomials and a dimension bound by counting monomials.
The remainder uses finite subset deletion and univariate division.
