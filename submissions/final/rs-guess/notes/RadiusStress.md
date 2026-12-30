# Many independent dependencies on sites hit at least three times

This is a necessary condition on low average overlap lists at the
[selector targets](../radius_target.py). It applies to all three layers
of the larger-middle layout and the first two balanced layers.
The condition is on the simultaneous interpolation equations. It does
not follow by simply having more rows than columns.

Use the random domain and marked lists of [RadiusForce](RadiusForce.md).
Take more than 2⁷⁷ distinct polynomial tuples on L0 and L1, or 2⁷⁶ on
L2, with m marked agreements each and distinct locations on the marked
support. Assume the mean number of common marks of two independent
uniform labels, including repetitions, is at most 1.02 m²/n. Individual
pairs may have arbitrarily large overlap up to the degree bound.

Except with probability below 2⁻²⁷⁷ across all rows, each such list
forces a sample of t distinct labels with the following property.

| Layout | Layer | n | k | m | t | Excess dependencies B | Rational rank at least |
|---|---|---:|---:|---:|---:|---:|---:|
| Balanced | L0 | 14,155,776 | 21,734 | 48,902 | 934 | 2,100,000 | 78 |
| Balanced | L1 | 4,980,736 | 1,362 | 3,065 | 5,242 | 330,000 | 194 |
| Larger middle | L0 | 13,893,632 | 21,734 | 47,815 | 962 | 1,900,000 | 73 |
| Larger middle | L1 | 5,373,952 | 1,362 | 3,269 | 4,936 | 510,000 | 268 |
| Larger middle | L2 | 2,752,512 | 101 | 253 | 31,220 | 80,000 | 527 |

## What the dependencies mean

Use a separating scalar realization family of the sample with the
observed evaluation vector in its projected closure. The conclusion
concerns the generic point of one such family. Subtract the first
polynomial. At each site j with C_j ≥ 2 marked labels, their
coefficient variations evaluated at x_j lie in a space of dimension
at most two containing them and the constant vector. Indeed if M is
the minimal polynomial of x_j over the coefficient field, write
f_i−f_a = M Q_i for a marked reference label a. By differentiating
coefficients as in [RadiusTangent](RadiusTangent.md), the variations
are in the span of the constant vector and (Q_i(x_j)) over the hits,
taking Q_a = 0. Enlarge this to any plane if necessary.

Choose any basis of the annihilator of that plane and use its C_j−2
rows to test the evaluation vectors of arbitrary polynomial variations.
Stack the tests to form a matrix with T = sum_j (C_j−2)₊ rows
and K = (t−1)k columns. Sites with only two hits contribute nothing.
Keep any min(T,K) rows. **Every such choice has at least B independent
linear dependencies** for this same family and any choices of planes
and bases as above.

A dependency, also called a stress here, gives residues λ_ij at
marked incidences by taking the indicated combination of local rows.
These arrays determine the dependencies uniquely since each local
basis is independent. At each site their sum is zero. At each label

    sum_j λ_ij x_j^a = 0    for 0 ≤ a < k.

The first label also satisfies these identities by summing over the
others. Thus a nonzero row of residues uses at least k+1 sites, all
of them hit at least three times in the original sample.

For each dependency form the column of rational functions with
entries sum_j λ_ij/(Z−x_j). A basis of the dependency space gives a
matrix of such columns. If its rank over the rational function field
is b, project to b rows preserving that rank. This is injective on
dependencies by uniqueness of partial fractions. On a row with u
eligible sites the moment conditions leave dimension (u−k)₊ by
Vandermonde interpolation. Consequently

    B ≤ sum over the b rows of (u−k)₊ ≤ b(m−k).

This proves the last column. In particular for *any* fewer labels
than this column, a nonzero dependency survives setting all their
residues to zero. This argument concerns erasing residues, without
recomputing the planes or the original site multiplicities.

## A restriction for every variation basis

The two rational ranks interact. Write R_i(Z) for the rational
functions of a stress and v_i(Z) for a polynomial variation, with
v₁ = 0. Then

    sum_i R_i(Z) v_i(Z) = 0.

Indeed the residue at x_j vanishes by the local plane condition,
and there are only simple poles. Each R_i is O(Z^(−k−1)) at infinity
by the moment identities. Each v_i has degree below k, so the sum
is a polynomial vanishing at infinity. The constant all-ones vector
is orthogonal to the stress as well by the zero sums at each site.

Let r be the rational rank of the variation columns. Adjoin the
all-ones column, independent because the first variation row is
zero. Choose **any** set J of r+1 rows preserving this enlarged
rank. A stress supported inside J vanishes by orthogonality. Thus
projection of stresses onto the complement of J is injective, giving

    B ≤ sum_{i outside J} (u_i−k)₊,       r+b+1 ≤ t.

This holds on the same family as the determinant restriction of
RadiusTangent. In particular it matters which rows are omitted.
A label with at most k triple-or-higher hits contributes nothing
to the required capacity of the complement, however many times
it occurs at doubletons.

## Forcing both free coefficients and dependencies

Let s count sites hit at least twice and h count all marks on them,
so T = h−2s. Let d be the transcendence degree of the anchored
coefficients. The variation space has dimension d over the coefficient
field as in RadiusTangent, preserved upon extension. The matrix kills
that space, so its rank is at most K−d. It suffices to force

    d − (K−T)₊ ≥ B.                                         (1)

This subtracts the shortfall even when T fluctuates below K and
credits no dependencies forced just by T exceeding K.

Use W = 2k, F = 64−log₂(W+k), G = log₂(1+k/W), p = m/n and

    H(y) = 1−(1−y)^(t−1) (1+(t−1)y).

At each site give an empty mask weight e rounded up from 1−H(p)
and a specified mask of size c ≥ 2 weight p^c (1−p)^(t−c).
Divide by an upper bound z on e+H(p). The product prior P has

    log₂ P = n log₂(e/z) + s (t log₂(1−p)−log₂ e)
             + h log₂(p/(1−p)).

By the fixed-pattern count in RadiusForce, outside an event of
probability at most 2⁻²⁸⁰ per trial a positive value of

    F s + log₂ P − GK − log₂(K+1) − 280

forces a family with Fd larger than that value. Subtract F(K−T)₊
from the score. It remains to lower-bound its mean on independent
uniform sampled labels. Repetitions cost less than one bit as the
score is bounded above by 64n and the chance is at most C(t,2)/2⁷⁶.

## Estimating the shortfall

Write y_j for the original site frequencies. Their sum is m and
sum_j (y_j−p)² ≤ n p²/50 by the mean overlap hypothesis.
The expectation of T is the sum of the binomial expectations of
(C_j−2)₊. Each expectation is convex in y_j, since the second
derivative is t(t−1) times the binomial average of the nonnegative
second differences. Therefore

    E T ≥ tm−2n+(2n+(t−2)m)(1−p)^(t−1) ≥ K.

Given all but one label, T varies over an interval of length at most
m since adding that label raises T by between zero and m. The variance
is at most tm²/4 by the independent-coordinate variance inequality
(or expose labels in order and sum the variances of the martingale
increments, each conditionally in an interval of length m). Hence

    E (K−T)₊ ≤ E |T−E T| / 2 ≤ m sqrt(t)/4.

For s the binomial formula gives E s = sum_j H(y_j). Its second
derivative per site is t(t−1)(1−y)^(t−3)(1−(t−1)y). The negative
part is largest at 2/(t−1) and bounded by t²/6 for t ≥ 100, since
exp(−2(t−3)/(t−1)) < 1/6. Taylor's inequality gives

    E s ≥ n H(p) − n t² p²/600.

Finally the expected discarded singleton count is the sum of
t y_j (1−y_j)^(t−1). Jensen with weights y_j/m, whose mean frequency
is at most 1.02p, gives

    E h ≤ tm (1−(1−1.02p)^(t−1)).

Run `python radius_stress.py` with assertions enabled. It checks
the signs of the score coefficients, applies these bounds with
directed integer arithmetic and charges 281 bits. The resulting
lower bounds on the adjusted mean in units of F, rounded down, are
2,173,486, 341,449, 1,989,555, 529,391 and 86,472 respectively.
Thus a distinct sample forces (1). The union costs at most 5 · 2⁻²⁸⁰.

This leaves two issues. One must still exclude families supporting
these dependencies, and the mean overlap hypothesis leaves more
concentrated lists untreated. No change to a draw count follows yet.
