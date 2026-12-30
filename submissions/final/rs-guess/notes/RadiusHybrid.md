# Triple comparisons within larger samples

This strengthens both full-reference rows of [RadiusTriples](RadiusTriples.md).
One triple can earn an extra comparison at every common outside hit,
even in a much larger sample. The other labels earn pair comparisons
on the remaining sites. The proof counts degrees separately after
canceling common roots. It does not award that bonus independently
to every triple.

Use the same random domain, distinctness assumption and table model
as RadiusTriples. In particular P is a set of m reference matches
and the other tuples each have m chosen matches. Except with probability
below 2⁻²⁶⁸ in total, the following holds for all choices simultaneously.

| Layer | n | k | m | h | Fewer than this many other labels have at least h marks in P |
|---|---:|---:|---:|---:|---:|
| L0 | 14,155,776 | 21,734 | 48,902 | 21,334 | 400 · 2³¹ |
| L1 | 4,980,736 | 1,362 | 3,065 | 1,355 | 7 · 2³⁵ |

Take each list member as the reference in turn. Greedy selection,
removing a chosen label and its neighbors, gives the following
consequences if a list larger than 2⁷⁷ exists.

| Layer | Extracted size above | Pair intersection at most |
|---|---:|---:|
| L0 | 2³⁷ | 21,333 |
| L1 | 2³⁹ | 1,354 |

Indeed the removal cost including the chosen label is at most the
last column of the first table. These are auxiliary sublists. The
protocol list caps are unchanged.

## Interpolation with arbitrarily many labels

Here is a general form of the root argument. Subtract the reference
and use a scalar projection preserving nonzero differences and the
exact zero sets R_i on P. Write a_i=|R_i| and

    f_i = u_i product_{j in R_i} (Z−x_j),   deg u_i < k−a_i.

Ignore inactive inside points, those in all or none of the R_i.
Let L count active points and K=sum_i (k−a_i). At each of s outside
points prescribe equality among a group of two or more labels. For
an order of the labels let b_i count outside hits of i with at least
two earlier hits at that site.

Classify each active inside point at the first label i where its
membership bit differs from the first bit. Let A_i collect the points
changing from absent to present and B_i the ones changing from present
to absent. These sets partition the active points, and are empty for
the first label. Write α_i=|A_i| and β_i=|B_i|. In a separating
realization the transcendence degree of the active locations, the
coefficients of the u_i and the tested outside locations is at most

    L + K − sum_i min(b_i, k−a_i+α_i+β_i).                  (1)

This holds on the open set with exact membership on active points,
distinct locations, and nonzero pair differences after cancellation.

Reveal each new group of inside locations and u_i together in order.
At every prefix divide out all roots common to the prefix. This
normalization is known without revealing their locations, since only
previously split factors appear in the normalized polynomials. Thus
each outside point having two earlier hits is algebraic over the data
already revealed. At the new step every earlier normalized polynomial
is multiplied by the monic root polynomial B of B_i. The new one
has form V times a known product of previously split factors, with
V=u_i times the monic root polynomial of A_i. Dividing by the known
product gives prescribed values of V/B at the b_i locations. None
of those locations is an inside root.

The denominator is monic of degree β_i, the numerator has degree
below d=k−a_i+α_i, and the two are coprime by exact membership.
The map (v,c) ↦ vB−Vc on degrees below d and β_i is an isomorphism
onto the polynomials of degree below d+β_i by the coprimality
argument in RadiusTriples. Thus the prescriptions have linear rank
min(b_i,d+β_i). The inside locations are algebraic over the resulting
coefficients and u_i is then recovered by division. At the end all
remaining outside locations are algebraic by separation. Summing
the costs proves (1).

## A fixed triple and unrestricted pairs

In a trial on t≥3 labels, use the first three as the distinguished
triple. At T sites test equality of those three, at each other tested
site just one arbitrary pair from the entire sample. For the proof,
order the distinguished triple first, choosing its last label as in
RadiusTriples. Among the inside points present in exactly two of
the three sets, the largest class missing one label is chosen to
miss that last label. The degree bound on the difference of the
other two then gives

    T ≤ k−a₃+α₃+β₃−1

in this proof order. Points that split only after the third step
were common or absent throughout the triple and do not affect the
inequality. Hence (1) saves T parameters. There is no cost for
choosing the proof order since the equations being counted do not
depend on it.

For a comparison e between i and j, put c_e=|R_i ∩ R_j|. Cancel
all its common factors as in [RadiusReference](RadiusReference.md).
After cancellation the total degree including coefficients and
inside locations is at most k−c_e. At a triple use any fixed two
comparisons forming a tree on the three labels. The probability
for one fixed description is bounded by

    (K+1) q^K product_e ((k−c_e)/q),                       (2)

where q=2⁶⁴ and the product has s+T factors. Indeed apply the same
generic affine slice by coefficient rank as in RadiusTriples.
The dimension is at most L+K−T by (1). The degree sum is bounded
by the product of the individual degrees by successive hypersurface
cuts. The grid count with isolated slice fibers is divided by q^(L+s).
This gives (2) after summing over ranks. This proof works without
exposing the active inside locations as constants.

## Reward for the distinguished comparison

Group labels by exact a between h and k−1. Use w=m−k+1 chosen
outside marks. Suppose a class has at least N labels, where N is
2³¹ or 2³⁵ respectively. The inside priors and their uniform charges
are unchanged from RadiusTriples. Sample with replacement.

For the mixed trials put weight 1 on an empty outside site, z/choose(t,2)
on each pair and z₃ on the distinguished triple. Charge n log₂(1+z+z₃).
At occupancy C≥2 use all compatible pair choices unless all three
distinguished labels hit, in which case use the triple instead.
Conditional on the hit indicators at one site, each hitting slot is
independently drawn from the conditional label distribution. The
expected c_e for any two hitting slots is at least h²/m. Convexity
and (2) give an expected reward per comparison of at least

    F = log₂(q/(k−h²/m))

before description costs. The conditional baseline pair reward uses
the arithmetic-geometric mean over the choose(C,2) choices. It is

    F + log₂(z/choose(t,2)) + log₂ choose(C,2).

For the triple the analogous lower bound is 2F+log₂ z₃, exceeding
the displayed baseline by at least F+log₂(z₃/z). This compares
lower bounds, so it remains valid even when the actual pair prices
are higher. For site frequency y the distinguished event has probability
y³, independent of t. Thus add y³ times that last increment to the
binomial pair reward, retaining the same truncated multiplicity bonus.

For both mixed and pair-only trials there are at most tw/2 occupied
tests. The formal score on repeated samples is at most 66tw since
each site earns at most 132 bits including the choice of pairs.
The checker deducts 66tw choose(t,2)/N. This tighter bound on the
repeat contribution permits the smaller auxiliary class sizes.

## Verification

Run `python radius_hybrid.py` and `python radius_triples.py`. The latter
rechecks the original trials. The JSON uses the same units. In the
new mixtures a negative last entry −g means z₃=gtw/(1000n) and
the distinguished triple rule at the indicated sample size. Positive
last entries use the original pair-only weighted slice. Directed
rounding gives the following margins in millionths.

| Layer | Trials | Sizes using a distinguished triple | Margin |
|---|---:|---|---:|
| L0 | 10 | 3, 5, 13, 21 | 30,258 |
| L1 | 13 | 5, 6, 13, 21, 64 | 7,059 |

The union over exact classes and trials costs at most
(400·10+7·13) 2⁻²⁸⁰ < 2⁻²⁶⁸. The proof still allows many labels
with lower pair overlaps. It gives no L2 reduction and no new
ordinary draw count.
