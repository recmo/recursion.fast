# A limit on counting ordered incidences at the balanced targets

The first two layers of the [balanced size model](RadiusBlend.md)
need a new source of constraints. This obstruction also applies to
the first layer of the larger-middle alternative. It concerns a
proof method, and makes no claim that the incidence families below
come from polynomials.

| Layout | n | k | m | D | Extra allowance e per label | u | R |
|---|---:|---:|---:|---:|---:|---:|---:|
| Balanced L0 | 14,155,776 | 21,734 | 48,902 | 50 | 197 | 11 | 104 |
| Balanced L1 | 4,980,736 | 1,362 | 3,065 | 54 | 11 | 14 | 28 |
| Larger middle L0 | 13,893,632 | 21,734 | 47,815 | 50 | 451 | 11 | 104 |

## Statement

Set L = 2⁷⁷+1. For each 2 ≤ t ≤ L fix at most 2¹⁶ arbitrary
subprobability distributions on masks of n sites by t abstract labels.
The priors can correlate sites and can depend on t. There is a family
of L distinct m-subsets of the sites with all pair intersections below k
such that for every ordered sample of t different members, and every
one of those priors π,

    sum_{compatible H} π(H) 2^[D (c(H)+et)] < 1.

Compatibility means that every named hit of H is present in the sample.
The following definition even allows the best order to vary with H.
Write s for the number of sites with at least two named hits and ℓ for
the total number of hits. Set K_i = (i−1)k and K = K_t. For a given
order let T_i sum (number of hits in the first i labels minus two)₊
over sites. Take

    c(H) = max_order min(ℓ−s−K, min_{1≤i≤t} (s+T_i−K_i)).

The family can also satisfy the site and two-site frequency conditions
of [RadiusDiffuse](RadiusDiffuse.md).

## Which arguments are covered

* The dimension score of [RadiusTrim](RadiusTrim.md) uses s+B−K.
  Here B ≤ ℓ−2s and B ≤ T_i+(t−i)k for every prefix. Retaining many
  compatible patterns and counting their multiplicity is allowed.
* For [ordered stars](RadiusBarrier.md), suppose P sites test pairs and
  the remaining nonempty sites are stars. The generous exponent in
  units of rank is P+sum min(k,A_j)−K, where A_j counts outgoing
  star edges. It is at most ℓ−s−K. In the first i labels the star
  edges at each site contribute at most one plus its term in T_i.
  The last t−i labels contribute at most (t−i)k. Pair and star types
  can be forgotten when summing prior weights. This covers the common
  order used by the rank proof. It does not cover an arbitrary larger
  lower bound on actual star rank.
* Applying the basic determinant bound (1) of
  [RadiusTangent](RadiusTangent.md) by taking the worst possible
  row basis, without any information about its rank or which rows
  it contains, gives at most s+T_i−K_i for any prefix containing
  the anchor. Include i=t for the first bound on c. A stronger
  restriction on the possible bases, or the multiple-root correction,
  need not obey these inequalities.

D rounds the per-constraint price up from log₂(2⁶⁴/(k−1)). The
dimension count has a still smaller price for positive codimension
and additional charges. For a nonpositive codimension estimate one
can always use probability one, which can add at most one to the
entire weighted score. For an ordered-star trial with a common rank
price between zero and D, concavity as in RadiusDiffuse gives the
same obstruction by taking the corresponding power of the displayed
score. The conclusion concerns these scores with the stated priors,
not all ways to use polynomial realizability.

## Paying for the exact number of marks

Take L independent uniform m-subsets. For a fixed tuple of row
identities write X for its incidence matrix and

    Z = sum_{H contained in X} π(H) 2^(uℓ).

Sample instead independent Bernoulli entries at rate q=2⁻ᵘ.
The unconditional expectation of Z is at most one. Conditioning all
row counts to equal m restores the required law, and gives E Z ≤ 2^(Ct)
for any C bounding the negative log₂ probability of one such row.
With p=m/n we can use

    C = 11 + m log₂(p/q) + (n−m) log₂((1−p)/(1−q)).

Indeed at rate p the probability of m is maximal by the binomial mass
ratio. Chebyshev puts at least half the mass within sqrt(2m) of m.
Twice the number of integers in that interval is below 2¹¹.
Change the rate to q by the likelihood ratio at m. Taking q below
p penalizes masks naming nearly all the hits in a row.

## One prefix controls every compatible description

Fix an order for the moment. At site j let X_j and Y_j count the
actual hits in the first i and last t−i labels. Write S for the number
of sites with X_j+Y_j ≥ 2. For compatible masks,

    T_i ≤ im − sum_j min(2,X_j),    s ≤ S.

For c evaluated in this order use ℓ ≥ c+s+K and c ≤ s+T_i−K_i.
Writing A=D−2u and v=D−u gives

    D(c+et) − uℓ ≤ A S − v sum_j min(2,X_j)
                        + v(im−K_i) − uK + D·e·t = G.

The fixed-order score is
bounded by Z 2^G. With θ=1/(R+1), Hölder bounds its θ moment by

    (E Z)^θ (E 2^(G/R))^(1−θ).

For the second expectation use independent Bernoulli(p) entries
and charge 2^(11t) for conditioning. Before removing the conditioning
add a(sum X_j−im)+b(sum Y_j−(t−i)m) to G. This vanishes on the
conditioned event. Put

    M = E 2^[(A 1_{X+Y≥2}−v min(2,X)+aX+bY)/R]

for independent binomials X and Y with parameters (i,p) and (t−i,p).
The log₂ moment is at most

    [Ct + (v−a)im − vK_i − uK + D·e·t − b(t−i)m
       + R n log₂ M]/(R+1) + 11t.

For t < ceil(10n/m) choose i = min(t,floor(1.48n/m)). The pairs
(a,b) are (14,0), (14,−7), (17,−3), (19,−1) on intervals of tm/n
cut at 1.5, 2.4 and 4.2, with equalities going right.
`python radius_prefix_limit.py` checks the bracket divided by R+1
is below −116t throughout. The code splits each binomial into counts
zero, one and at least two, with the exponential weights included.
It brackets powers of two by integer roots and uses upward-rounded
squaring for the log. The three analytic tails start at 2,895,
16,251 and 2,906.

To take the best order per mask, bound the θ power of the score by
the sum of the fixed-order θ powers. There are at most t! ≤ 2^(14t)
orders in the finite range. In the tail use G ≤ An−uK+D·e·t, which
holds for all orders at once by c ≤ s. The direct expected score
is at most 2^(Ct+An−uK+D·e·t) < 2^(−116t) by the checked initial
value and slope.

Finally Markov and the union over at most L^t ≤ 2^(78t) tuples and
2¹⁶ priors cost at most sum_{t≥2} 2^(16−13t) < 1/16.
The overlap and frequency checks use the same union bounds as
RadiusDiffuse. Thus the joint success probability is positive.
