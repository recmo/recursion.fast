# Bounding the list inside every affine subspace

At the 13/10/8 targets of [RadiusTarget](../radius_target.py), the following
bounds hold simultaneously except with probability at most 426 · 2⁻²⁸⁰.
For each row draw n independent uniform locations from any Q = 2⁶⁴
distinct field elements. No independence across rows is needed.
Take any table and any list of distinct scalar polynomials of degree
below k, each marking m agreements, with distinct locations on the
union of marks. All choices can follow the draws.

Every affine subspace of coefficient vectors of dimension at most R
over the algebraic closure contains at most M_R members of the list.

| Layout | Layer | n | k | m | R | M_R |
|---|---|---:|---:|---:|---:|---:|
| Balanced | L0 | 14155776 | 21734 | 48902 | 24 | 58743412461171546720162 |
| Balanced | L1 | 4980736 | 1362 | 3065 | 22 | 18753471251527631806330 |
| Balanced | L2 | 2490368 | 101 | 228 | 11 | 37049013018956284297802 |
| Larger middle | L0 | 13893632 | 21734 | 47815 | 24 | 96573336976852715442286 |
| Larger middle | L1 | 5373952 | 1362 | 3269 | 23 | 77778639758681950935547 |
| Larger middle | L2 | 2752512 | 101 | 253 | 12 | 3542595814059780743984 |

All bounds fit the existing caps of 2⁷⁷, 2⁷⁷ and 2⁷⁶. A separating
linear projection of a finite list of polynomial tuples exists over
the infinite extension by avoiding finitely many proper subspaces.
It preserves the marked agreements and cannot raise affine dimension.
The same bounds thus apply to tuples. There is no frequency hypothesis
in this theorem. The full list can have much higher affine rank.

## Induction and common roots

Set M₀ = 1 and M₁ = ceil((n−k+1)/(m−k+1)). On a line, anywhere
two distinct labels agree with the table all labels do. There are
at most k−1 such sites in the marked union. For h such sites the
list has size at most (n−h)/(m−h), increasing in h.

For r from 2 through R use the increasing bounds M_r in
[radius_flats.json](../radius_flats.json). Suppose L = M_r+1 labels
lie in an r-flat, passing to a subset if necessary. By induction
their rank is exactly r. Let H be the set of sites in their marked
union where all L agree with the table, including unmarked agreements.
Write h = |H|. All differences from the first label are divisible by
the product of the h distinct linear factors, so r ≤ k−h. At each
outside site with a mark, evaluation against the table cuts a proper
affine hyperplane of the flat. Thus at most M_{r−1} labels mark it.

## A simultaneous inequality for sampled labels

Use base two logs. Fix a trial (t,q) from the row for r. Condition on
the draws at a prescribed set H of h indices with distinct locations.
Consider t distinct labels from the list. Subtract the first and divide
by the common product above. The resulting polynomials are distinct,
have degree below k−h and rank at most r. Every pair of sampled marks
at an outside site still gives equality of the corresponding quotients.

For a fixed pattern prescribing one pair at each of s outside sites
and leaving the rest empty, the probability of such a realization is
at most

    2^(t+s+d) (k/Q)^(s−d) = 2^(t+P d−A s),
    d = r(k−h+t−1−r),  P = log(Q/k)+1,  A = log(Q/k)−1.

Indeed choose r spanning labels after anchoring, padding if necessary,
in at most 2ᵗ ways. Their coefficients and the coordinates of the
others give d parameters. As in [RadiusFrame](RadiusFrame.md), expose
the pairs in sequence, discarding components without a separating
point. On each component a carry costs probability at most k/Q by
testing one separating point before the fresh draw. Otherwise the
equation cuts dimension by at least one and at most doubles total
degree. For a prescribed sequence with i drops, expected degree is
at most 2ⁱ(k/Q)^(s−i). Sum over at most 2ˢ sequences with i ≤ d.

Give each outside site independently probability 1−q of being empty,
and q/binom(t,2) of each pair. Sum over realized patterns their prior
mass divided by the displayed probability bound. Conditional expected
sum is at most one. By Markov the sum is at most 2²⁸⁰ k nʰ except
with probability at most 2⁻²⁸⁰/(k nʰ). Union over at most nʰ sets
and at most k choices of h. This costs 2⁻²⁸⁰ per trial even for
adaptively chosen H.

Write C for the number of sampled marks at a site. Keep all sites
with C ≥ 2 and allow all binom(C,2) choices there. Taking logs and
using (n−h) log(1−q) ≥ n log(1−q) gives

    Σ_outside G(C) + (P r − log n)h ≤ fee,
    fee = P r(k+t−1−r) + t + 280 + log k − n log(1−q),
    G(0) = G(1) = 0,
    G(c) = price + log binom(c,2)  for c ≥ 2,
    price = A + log(q/((1−q) binom(t,2))) > 0.

## Mixing sample sizes

Draw t distinct labels uniformly without replacement. For x labels
marking an outside site set z = max(0,(x−j)/L), using the row's
integer j. Then

    Σ_outside z ≥ m−h−nj/L,    0 ≤ z ≤ M_{r−1}/L.

Until hit j+1 the next conditional hit probability is at least z.
Couple with independent uniform random numbers to lower bound the
tails through j+1 by those of B distributed as Bin(t,z). Hence

    E G(C) ≥ g_t(z) = Σ_{i=1}^{min(j,t−1)} b_i Pr[B ≥ i+1],
    b₁ = price,   b_i = log((i+1)/(i−1)) for i ≥ 2.

For each row the checker verifies nonnegative v,u and weights w on
trials satisfying

    v + Σ w g_t(z) ≥ z   throughout the interval above,
    u + Σ w(P r − log n) ≥ 1,
    vn + u(k−r) + Σ w fee < m−nj/L.

Sum the first inequality over outside sites, add h using the second,
then use the expected pattern inequalities and h ≤ k−r. This gives
Σ_outside z + h < m−nj/L, a contradiction.

Run `python radius_flats.py` with assertions enabled. Each JSON row
is [M_r,j,offset,common,terms] with terms [t,10⁸q,weight]. Multiply
offset, common and weights by 1001/(1000 · 10¹⁴) for v,u,w. The
checker uses lower binary logarithms in units of 2⁻²⁴ and reciprocals
for upper bounds. Using the same upper P on both sides is safe since
d ≥ 0. Binomial masses through j are rounded up at scale 10⁸⁰,
giving lower tails. At each left endpoint the lower bound on the
monotone combination covers through its value rounded down at scale
10¹⁴. Iteration covers the full interval. The last column before
the trial total reports the minimum fee slack in parts per million
of m. The six trial counts sum to 426.

## Application to samples from high-rank lists

Now suppose the full list has size N above the layer cap D and each
site has marking frequency at most y = 1.01m/n. Draw t slots iid
from the list. Except with the stated probability, every group of
at most a slots is affinely independent and every group of at most
b slots marking a common site is affinely independent.

| Layout | Layer | t | a | b | Failure upper bound in parts per billion |
|---|---|---:|---:|---:|---:|
| Balanced | L0 | 934 | 6 | 934 | 78368 |
| Balanced | L1 | 5242 | 5 | 5242 | 4322830 |
| Balanced | L2 | 34730 | 3 | 9 | 2444768 |
| Larger middle | L0 | 962 | 6 | 962 | 149445 |
| Larger middle | L1 | 4936 | 5 | 4936 | 2243394 |
| Larger middle | L2 | 31220 | 3 | 9 | 22833 |

A minimal dependent group of i slots has its last label in the
affine span of the first i−1. For 2 ≤ i ≤ a charge binom(t,i)
times M_{i−2}/D. For the site condition charge for 2 ≤ i ≤ min(b,R+2)

    n binom(t,i) y^(i−1) min(y,M_{i−2}/D).

The first i−1 must mark the specified site and the last must both
mark it and lie in their span. When b=t add n binom(t,R+3)y^(R+3)
for any site with at least R+3 marks. These are sample probabilities
conditional on the domain theorem.

In the four balanced L0 rows of [RadiusFrame](RadiusFrame.md), impose
both independence conditions on the same rank ≥ 285 sample. The score
in dimension units is at most 2n, so discarding bad samples costs at
most 2219 more in expectation. Independence is open for each fixed
group, hence persists at the generic point of a component through
the realization. The four simple-site image dimensions are now at
least 1582701, 943894, 392741 and 674547 respectively, with the
same frequency and correlation hypotheses as before. The combined
domain exception costs at most (426+9) · 2⁻²⁸⁰.

## A polynomial representation of stresses

For such an L0 sample consider the local planes in
[RadiusStress](RadiusStress.md) containing the constant vector and
the local quotient vector there. They contain the slope vector by
the product rule. Each stress gives polynomials

    P_j(U) = Σ_i λ_ij f_i(U).

The residues sum to zero at j, so local affine independence makes
this map injective at every site. Both P_j and its derivative vanish
at x_j by agreement and slope annihilation. For any fixed set J of
s sites supporting a space of stresses put

    B(Z,U) = Σ_{j in J} P_j(U) ∏_{l in J, l≠j} (Z−x_l).

Evaluation at Z=x_j recovers P_j up to a nonzero factor. The k moment
identities at every label give degree in Z at most s−k−1 by expansion
at infinity after dividing by the full product. On setting U=Z both
B and its U derivative vanish at all s locations. Their diagonal
degrees are at most s−2, hence both vanish identically. Thus division
by (U−Z)² embeds the supported stress space into polynomials of
bidegree at most (s−k−3,k−3). In particular any nonzero stress needs
at least k+3 sites. This representation still leaves open how to
exclude high-rank lists at the target agreement counts.
