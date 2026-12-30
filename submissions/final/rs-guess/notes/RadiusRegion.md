# A dense region with different interpolation points per label

This is a conditional ordinary list bound at all three balanced targets.
It covers some nonuniform lists without a common root set, derivative
assumptions, a dictionary or a bound on the largest pair intersection.
It also gives an alternative for every choice of the region, even if
the residual marks cluster. It does not settle the diffuse case.

## Statement

Use independent uniform evaluation points from a set of size 2⁶⁴ in
a field. Require distinct points on the union of the marks. Labels
are distinct tuples of polynomials of degree below k marking m matches
to a single table. Choose any set P of m sites after observing the
domain. For each row below consider labels with between h and k
marks in P inclusive. Write w=m−k and N=2²³.

| Layer | n | k | m | w | h for C=1.1 | h for C=2 | h for C=4 |
|---|---:|---:|---:|---:|---:|---:|---:|
| L0 | 14,155,776 | 21,734 | 48,902 | 27,168 | 18,473 | 19,560 | 20,647 |
| L1 | 4,980,736 | 1,362 | 3,065 | 1,703 | 1,175 | 1,225 | 1,293 |
| L2 | 2,490,368 | 101 | 228 | 127 | 90 | 95 | 98 |

Except with probability below 2⁻²⁷⁶ across all nine cases, the
following statements hold simultaneously for every such choice.

* In any distribution on the indicated labels with each probability
  at most 1/N, select any w of the label's marks outside P, possibly
  at random conditional on the label. Write y_j for the probability of
  selecting site j. Then **sum y_j² > C w²/n**. In particular any
  sublist with mean residual intersection at most C w²/n, computed
  by two independent draws with replacement, has fewer than N labels.
* There is a set B outside P with fewer than n/C sites such that all
  but fewer than N of these labels have at least k+1 marks in P ∪ B.
  A label with r marks in P must therefore add at least k+1−r in B
  unless it is exceptional. The same B works for the whole family.

For example, let P consist of the marks of any one reference label.
Every other label shares at most k−1 of them by the root bound. On L0,
among labels sharing at least 20,647 marks with that reference, all
but fewer than 2²³ must reach 21,735 marks in the union of P and a
single further set of fewer than 3,538,944 sites. There is no charge
for choosing the reference from a large list.

To see the second assertion, restrict to a finite family of labels.
If there are fewer than N, take B empty. Otherwise minimize the squared
norm of the vector y over the compact convex set of feasible laws on
(label, selected subset) with the marginal caps. At a minimizer y,
every feasible vector x satisfies y·x ≥ y·y by differentiating along
the segment to x. Take B where y_j > Cw/n. Its size follows from
sum y_j=w. If N labels each had w marks outside P ∪ B, the uniform
law on those labels choosing those marks would give y·x ≤ Cw²/n,
a contradiction. The result extends to arbitrary families since
there are only finitely many candidate sets B and failure of each
has a finite witness.

## Charging for the interpolation points once per region

Fix P and condition on its locations, discarding choices where required
interpolation points coincide. Take t abstract labels and specify
h marked sites in P for each. The h-subsets may differ. There are at
most 2^(tm) choices. Take a scalar projection separating the tuples.
Introduce m unknown scalar table values on P. Each polynomial is now
the degree-below-h interpolant of its h values plus the monic product
of its h linear factors times a polynomial of degree below k−h.
This gives a linear parametrization with

    K = m + t(k−h)

unknown coefficients. No independence of the table values is
assumed. This is the saving over paying tk coefficients even when
the h-subsets have empty common intersection.

At each of s selected sites outside P specify one pair of labels that
agree there. Each such equality is homogeneous and linear in these K
parameters, with location degree below k. On the separating open set
each of the s locations is algebraic over the parameters, being a
root of a nonzero polynomial. The ordinary location codimension on
the outside sites is therefore at least s−K.

Use the weighted slicing bound of [RadiusDimension](RadiusDimension.md)
with W=k on these equations. The only required properties of the
coefficient parametrization are linearity, the location degree bound,
and separation on an open set. A generic slice through a kernel can
meet the separating condition since it holds at some solution there.
Set F=64−log₂(2k), rounded down in units of 2⁻²⁴. The probability for
this pattern conditional on P is at most

    (K+1) 2^[−F s + (F+1)K].

For s≤K this follows from probability at most one. For s>K the
rounding weakens the bound. The estimate is uniform over the exposed
coordinates, so it remains valid after averaging over them.

## Paying for pairs and choosing a sample

Give P uniform prior weight and charge at most m log₂(2.72 n/m)
bits. Give each specified collection of inside masks weight 2^(−tm).
Outside P use weight 1 for an empty site and z/choose(t,2) for
each possible pair, normalizing by 1+z. For any distinct sample, let
c_j count selected residual marks at site j. Keep one pair wherever
c_j ≥ 2. All choose(c_j,2) choices give different compatible patterns.
The log of the sum of realized prior weights divided by the probability
bounds above is at least

    sum_j g(c_j) − n log₂(1+z) − m log₂(2.72 n/m)
      − tm − (F+1)K − log₂(K+1),

where g(0)=g(1)=0 and at c≥2

    g(c) = F + log₂(z/choose(t,2)) + log₂ choose(c,2).

We charged the outside normalizer on all n sites. The random variable
before taking the log has expectation at most one over the domain.

Assume an offending law with sum y_j² ≤ C w²/n. Draw t independent
labels and their residual sets. At a site of frequency y the count
is binomial with parameters t,y. Let G(y) be the expectation of g.
Use site weights y/w on positive y, with p=w/n. The expected sum
of g divided by n is the weighted mean of p G(y)/y. For nonnegative
multipliers a,b one can lower bound this by the minimum over 0<y≤1 of

    p G(y)/y + a(p/y−1) + b(y/p−C).

Both adjustments have nonpositive mean. The checker uses the first
pair price times the probability of at least two hits, plus terms
Pr[c≥i+1] log₂((i+1)/(i−1)) for i=2 through 16. The sum telescopes
to a lower bound for G, increasing in y.

For a repeated identity drop the outside hits of each duplicate
occurrence and replace it by a distinct unused label with its h inside
matches. The prior allows unused outside marks. Each deleted hit
costs at most 64 bits as verified by the maximum g. The expected
deduction is at most 64w choose(t,2)/N, since each pair repeats with
probability at most 1/N. The support contains at least N≥t labels.
This is a deduction on the combinatorial lower score, so no independence
after repair is needed.

## Reproduction and limits

Run `python radius_region.py` with assertions enabled. The script uses
the directed log and binomial routines from [RadiusBlend](RadiusBlend.md).
In its trial rows C and z are in tenths, the two multipliers in
thousandths. On each interval evaluate the increasing lower gain at
the left endpoint and divide by the right endpoint. Evaluate the
decreasing adjustment at the right and the increasing one at the left.
The first interval also covers arbitrarily small positive frequencies.
After the collision deduction the lowest expected score bound is
541,150 bits. A distinct sample therefore attains more than 280 bits.
Markov and a union over the nine fixed trials cost at most
9 · 2⁻²⁸⁰ < 2⁻²⁷⁶.

The result gives an obstruction to dense clusters with spread-out
remaining marks at the proposed radii. It allows a family to avoid
dense regions entirely or to place enough further marks in B. It
does not justify changing the ordinary list prices or draw counts.
