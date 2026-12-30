# A shared outside match fixes the scale on L2

Use the model of [RadiusReference](RadiusReference.md) with n = 2,490,368
independent uniform draws from q = 2⁶⁴ field elements. Require distinct
locations on the marked support and reference sites. Let P consist of
228 matches of a reference tuple of polynomials of degree below 101.
Each other distinct tuple has 228 chosen matches to the same table.

Except with probability below 2⁻²⁷⁵, **fewer than 2⁵⁴ other tuples have
100 marks in P**, simultaneously for all choices after the draws.
The earlier L2 result covered a region of only 144 reference sites.

Thus from any list larger than 2⁷⁶ one can extract more than 2²²
members with pairwise mark intersections at most 99. Keep an arbitrary
member and remove it and its neighbors at each iteration. A nonzero
difference has at most 100 roots, so each iteration removes at most
2⁵⁴ members. With two shared outside matches the [second argument](#two-anchors-for-99-agreements)
also extracts at least 32 members with pairwise intersections at most 98.
The extracted lists may still exist. Bounding their sizes
requires a further argument before changing the draw count.

## Two cases

Take exactly 2⁵⁴ such neighbors. Their 100 inside marks are their
exact agreements with the reference on P. Each has 128 outside marks.

* If all outside frequencies are at most 1/8, apply the trials of
  [RadiusHybrid](RadiusHybrid.md) to this class with h = 100. The
  pointwise mixture need only cover 0 < y ≤ 1/8. This is the first
  row of the check below.
* Otherwise take a site a marked by more than 1/8 of the class. A
  uniformly chosen 200-subset of P contains the entire inside set
  of any fixed neighbor with probability C(200,100)/C(228,100).
  By averaging, some subset retains at least
  2⁵¹ C(200,100)/C(228,100) ≥ 2²⁵ neighbors marking a. Here C is
  the binomial coefficient. Use exactly N = 2²⁵ of them with w = 127
  remaining outside marks each. Their new frequencies may be arbitrary.

## Counting anchored comparisons

Subtract the reference. Each difference vanishes at its 100 inside
marks and is nonzero at a. All differences have the same value there.
Project to scalars over the algebraic closure preserving distinctness
and this nonzero value, then divide by that value. If R_i is the
inside set, the resulting polynomial is exactly

    f_i(Z) = product_{j in R_i} (Z−x_j)/(x_a−x_j).

There are no free coefficients. For a comparison of i and l let
D and E be the monic products on the two directed set differences.
Both degrees are d = 100−c, where c = |R_i ∩ R_l|. After cancellation
the comparison at x reads

    D(x) E(x_a) − E(x) D(x_a) = 0.

Describe a at cost log₂ n and condition on its value. Use the same
short or long inside descriptions as RadiusReference with m = 200
and h = 100. For the short prior the expected active count bound
uses concavity at h/m = 1/2, which is allowed. Only directed
differences are needed.

For pair-only trials expose the described inside locations. Require
distinct masks on every tested edge. Each tested outside location is
an independent draw constrained by a nonzero polynomial of degree at
most d. Thus the probability for a fixed description is bounded by
the product of (101−c)/q over comparisons. No distinction is required
between slots that are never compared.

For mixed trials test a distinguished triple at T sites and one
pair at each other tested site, for s sites total. Require the
sample masks distinct. We claim the probability is bounded by

    product over s+T comparisons of 2(101−c)/q.             (1)

Here the inside locations remain variables. Each comparison above
has total degree at most 2d. We show that on the open set of distinct
locations including the anchor, the dimension in L described inside
locations and s outside locations is at most L−T.

For the first three labels use the A_i, B_i partition and common
count g of [RadiusTriples](RadiusTriples.md), ordering them with
b₃ largest. Reveal all described inside locations except A₃ and B₃.
The normalized comparison of labels 1 and 2 uses only A₁ B₂ and
A₂ B₁, so the T triple locations are algebraic over the revealed data.
The anchor is another distinct root of this nonzero comparison. Hence

    T+1 ≤ 100−g−b₃ = α₃+b₁+b₂−b₃ ≤ α₃+b₃.

At each triple location and at the anchor we know the value of

    V/B₃ = (A₁/B₁) / (A₁(x_a)/B₁(x_a)),
    V = A₃ B₃(x_a)/A₃(x_a),

where the equality of ratios is imposed only at those locations.
The unknown numerator has degree at most α₃ and the denominator is
monic of degree b₃. They are coprime. By the interpolation lemma
of RadiusTriples, the T+1 equations have full row rank in the
α₃+b₃+1 coefficients. The unrevealed locations are algebraic over
these coefficients and contribute at most α₃+b₃−T parameters.
All other tested outside locations are then algebraic. This proves
the dimension claim, including when further sampled labels use
those same inside roots. Successive hypersurface cuts and the
[grid count](RadiusDimension.md) give at most q^(L−T) times the
product of the degree bounds in grid points. Divide by q^(L+s)
to obtain (1).

## Repeated draws and the numerical certificate

Use the prior, sum of realized weights divided by probability bounds,
and conditional Jensen argument of RadiusHybrid. Replace F by

    log₂(q / (r (101−100²/200))),

with r = 1 for pair trials and 2 for mixed trials. The coefficient
and rank charges vanish. Negative last entries in the anchored JSON
encode the triple price as in RadiusHybrid. A positive 1 denotes
a pair-only trial. The trial weights and dual use units of 10⁻⁷.

Sample t slots independently with replacement. For mixed trials
discard repeated samples at cost at most 66tw C(t,2)/N in expectation
as in RadiusHybrid. For pair-only trials discard just the sites
where a repeated label hits twice. Each equal pair of slots spoils
at most w sites, and the formal pair reward is at most 66 bits per
site including multiplicity. Thus deduct only 66w C(t,2)/N. All
remaining tested edges have distinct masks since normalization
makes the mask determine the label. The inside prior still describes
all slots, including repetitions. This permits t up to 112,156 here.

Run `python radius_anchor.py` with assertions enabled. Both branches
use the directed logarithms and binomial tails from radius_blend.py.
The checker includes the charge for choosing a in every anchored
trial, and rounds the repeat deductions up to whole bits.

| Case | Trials | Frequency interval | Minimum margin in millionths |
|---|---:|---|---:|
| Rare | 11 | (0, 1/8] | 21,278 |
| Anchored | 16 | (0, 1] | 7,669 |

As in RadiusReference the positive weighted lower bound forces a
trial score above 280 bits. Markov's inequality and the union over
27 trials give at most 27 · 2⁻²⁸⁰ < 2⁻²⁷⁵. The anchor, reference and
retained class can all depend on the domain. Only the anchor index
and the inside and outside descriptions enter the count.

## Two anchors for 99 agreements

Now count tuples with exactly 99 agreements on P, all marked.
They can have one further root outside P, so select 128 outside
marks at which the difference from the reference is nonzero.
Suppose there are 2⁷¹ such tuples. Choose an outside site common
to more than 1/32 of the class, restrict to those tuples and
remove this mark. Repeat once. If either choice fails, apply the
rare trials to all surviving tuples, using 127 outside
marks each. In the first round discard one arbitrary mark per
tuple, which cannot increase any frequency before sampling.
At least 2⁶⁶ tuples survive. The repeat deduction uses this lower
bound on class size. The same rare trials cover both rounds.

If both choices succeed, average over 190-subsets of P. Since

    2⁷¹ C(190,99) / (32² C(228,99)) ≥ 2²⁵,

retain N = 2²⁵ tuples and use their remaining 126 marks. Charge
2 log₂ n for choosing the two anchor indices a,b. Condition on
both locations. Subtract the reference and project preserving all
nonzero values needed for exactness and distinctness. Divide out
any roots common to the entire sample on P, then scale so the
first anchor value is 1. Denote the second anchor value by Y ≠ 0.

Write H_i for the monic product on the remaining inside roots of
label i. With L_a,L_b the two linear Lagrange basis polynomials
at the anchors, the normalized polynomial is

    H_i(Z) [L_a(Z)/H_i(x_a) + Y L_b(Z)/H_i(x_b)].

Thus distinct sampled labels have distinct masks. Every comparison
is linear in the single shared Y. For pair trials expose all described
inside locations, cancel common roots of each pair, and clear the
constant denominators. Total degree in Y and the tested location
is at most 99−c+1+1 = 101−c. All s locations are algebraic over Y
on the open set where the tested differences are nonzero polynomials.
For mixed trials keep the inside locations variable. Clearing all
four denominators gives total degree at most 4·99+100+1 ≤ 500.

### Dimension with an unknown ratio

In a mixed trial the dimension is at most L+1−T. The point requiring
care is that the first two polynomials can depend on hidden roots
through their denominators. Let G collect the roots still common to
the distinguished three after removing sample-wide common roots.
Order these three as before and put J = G B₃. Reveal all described
inside locations except A₃ and B₃. In place of Y reveal

    Y' = Y J(x_a)/J(x_b).

Divide the three polynomials by J and multiply by J(x_a). The first
two now have known root products A₁ B₂ and A₂ B₁ and known values
1,Y' at the anchors, so linear interpolation determines their
remaining factors. The T triple locations are algebraic over these
data. Including the two anchors gives

    T+2 ≤ 100−g−b₃ ≤ α₃+b₃+1,

where g counts all roots common to the triple before any division.
At these T+2 locations the third rational function equals the known
first function. It has form B₁ B₂ V/B₃ with V a scalar times A₃
times the remaining linear or constant factor. Divide by the known
nonzero B₁ B₂ values. The numerator degree is at most α₃+1, the
denominator is monic of degree b₃, and exactness ensures coprimality.
Interpolation leaves at most α₃+b₃+2−(T+2) free parameters. These
determine the missing roots algebraically, hence also J and Y.
The remaining outside locations are algebraic as before.

At a fixed grid realization the linear equations either determine Y
or vanish identically in Y. Count the first case by isolated fibers.
For the second, fix one generic value of Y avoiding all excluded
values across the finitely many feasible grid realizations. This
additional linear equation makes these fibers isolated without
increasing degree. By the same grid bound, summing both cases costs
a factor of at most 2q, or 65 bits, over the product of degree/q
per comparison. This works even for Y in the algebraic closure.

### Check and consequence

The second pair of checks in `python radius_anchor.py` uses the
same repeat deductions and priors. For short samples the activation
estimate uses the exact weight 99 even though 99/190 exceeds 1/2.
Concavity holds on the whole unit interval.

| Case | Trials | Frequency interval | Minimum margin in millionths |
|---|---:|---|---:|
| Rare | 8 | (0, 1/32] | 34,354 |
| Two anchors | 17 | (0, 1] | 13,163 |

There are 52 trials across both results, so the joint exception
probability is below 2⁻²⁷⁴. A tuple marking at least 99 sites in P
with 100 actual agreements can mark the extra one by dropping an
outside mark. Thus each reference has fewer than 2⁷¹+2⁵⁴ neighbors
sharing at least 99 marks. A list larger than 2⁷⁶ yields at least
32 members with pair intersections at most 98 by the same greedy
argument. This smaller sublist trades size for a stricter overlap
bound.
