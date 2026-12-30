# Bounding the number of close neighbors of a reference polynomial

This removes the residual spread assumption of [RadiusRegion](RadiusRegion.md)
when a reference polynomial tuple supplies the values in the region,
with the thresholds below. The inside subsets may differ across labels.
There is no assumption on correlations, common cores, derivatives or
the distribution of marks outside the region.

## Statement

Take n independent evaluation points from a set of q=2⁶⁴ distinct field
elements. Consider distinct polynomial tuples of degree below k, each
with M marked matches to one table. Require distinct locations on the
marked support and the reference sites. Pick a reference polynomial
tuple of degree below k agreeing with the table on a set P of m sites.
The choice of table, reference, sites and marks can follow the draws.

Except with probability below 2⁻²⁷³ in total, simultaneously for
all choices and all four rows, **fewer than N other labels have at
least h marks in P**.

| Layer | n | k | M | m | h | N |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 14,155,776 | 21,734 | 48,902 | 48,902 | 21,534 | 2⁴⁰ |
| L1 | 4,980,736 | 1,362 | 3,065 | 2,850 | 1,361 | 2⁴⁰ |
| L1 | 4,980,736 | 1,362 | 3,065 | 2,450 | 1,352 | 2⁴⁰ |
| L2 | 2,490,368 | 101 | 228 | 144 | 100 | 2⁴⁶ |

On L0, use each list member in turn as reference, taking all its
marks as P. Joining pairs with intersection at least 21,534 gives
maximum degree below 2⁴⁰. Greedily selecting a label and deleting
it and its neighbors extracts more than 2³⁷ labels of pair overlap
at most 21,533 from any list larger than 2⁷⁷. The ordinary pairwise
degree bound alone would give 21,733. The L1 and L2 rows apply to
fixed-size subsets of a reference's marks and do not imply this
full-neighborhood conclusion on those layers.

## Canceling roots

Suppose there are N such labels. Choose exactly h inside marks R_i
and w=M−k+1 marks outside P for each label. This is possible since
a nonzero difference from the reference vanishes at most k−1 times.
Subtract the reference on all labels and use a scalar linear projection
over the algebraic closure preserving distinctness and nonzero
differences from the reference. For a sample of t distinct labels write

    f_i(Z) = u_i(Z) product_{j in R_i} (Z−x_j),   deg u_i < k−h.

There are K=t(k−h) free scalar coefficients. An outside site can test
one pair i,l of labels that mark it. Divide their difference by all
factors shared by R_i and R_l. Its evaluation is still zero, since
the outside point is distinct from the inside points. Write
c_il=|R_i ∩ R_l|. The reduced polynomial is nonzero, of degree below
k−c_il, and linear in the free coefficients. Its two products depend
only on the two directed set differences.

For t≤20 describe only the sites in P that are marked by some but
not all of the sampled inside sets. These suffice to recover every
directed difference. They also give c_il=h−|R_i ∖ R_l|. No choices
of the omitted sites are needed, even for the common factors that
were divided out. For t>20 simply describe P and its t subsets.

## A degree bound specific to each tested pair

Fix such a description, expose only its described inside locations,
and prescribe s outside pair tests on distinct remaining indices.
Use any integer W with 2 ≤ W < q−k. For test j on pair i,l put
D_j=W+k−c_il. The probability of a separating realization is at most

    (K+1) (q/W)^K product_j (D_j/q).                         (1)

Here separation only needs the tested reduced polynomials to be
nonzero. To see the bound, group possible grid points by the rank r
of the s homogeneous equations on the K coefficients. As in
[RadiusDimension](RadiusDimension.md), take a common generic affine
slice of dimension r intersecting each kernel in a single separating
point. This is possible by transversality and the nonempty open
separation condition at each of finitely many grid points. Lift the
r slice coordinates by v ↦ v^W+v+a with generic constants, getting
W^r distinct lifts per selected grid point. Each lifted equation
has total degree at most its own D_j.

Use just the s tested coordinates and r lift variables. Every component
through a counted point has dimension at most r. Indeed on a nonempty
open subset all reduced polynomials are nonzero and the s locations
are algebraic over the lift variables. The sum of the component degrees
is at most the product of the D_j by successive affine hypersurface
cuts, retaining a component unchanged if an equation vanishes on it.
Each counted point is isolated in its fiber over the grid coordinates.
The grid slicing bound of RadiusDimension therefore gives at most
q^r product D_j lifted points at that rank. Divide by W^r and q^s,
bound (q/W)^r by (q/W)^K and sum over r. Unused coordinates do not
enter this count. In the short descriptions, there is no conditioning
on any location whose inside membership was omitted.

## Priors

All logs are binary. For long descriptions take P uniform among
m-subsets, then the t inside sets uniform among h-subsets of P.
Charge at most

    m log(2.72 n/m) + t log choose(m,h).

For short descriptions let x=h/m and A=m(1−x^t−(1−x)^t).
Activate each of n sites independently with probability A/n and
give each active site one of the 2^t−2 nonconstant masks uniformly.
Discard invalid descriptions. Under independent sampling of labels
with replacement the expected number of active sites is at most A
by concavity of 1−x^t−(1−x)^t and the total h inside marks per label.
Since A/n<1/2 the expected charge is at most

    A log(n(2^t−2)/A) + (n−A) log(n/(n−A)).

At each remaining site use weight 1 for no pair and z/choose(t,2)
for each pair. Charge n log(1+z) for normalization. Sum realized
prior weights divided by (1) over descriptions and tests. The
resulting nonnegative random variable has expectation at most one.

## Expected reward and mixture

For any distinct sample, choose one compatible pair everywhere
with at least two selected outside hits. All choices contribute.
At occupancy b≥2 the log reward before normalization is at least

    log choose(b,2) + log(z/choose(t,2))
         + average_{compatible pairs i,l} log(q/(W+k−c_il)).

This uses the arithmetic-geometric mean inequality. Other sites
earn zero. Subtract the inside and normalization charges, log(K+1)
and K log(q/W) to obtain the sample's lower score.

Evaluate this expression on independent uniform draws from the N
labels, including repeated draws for the moment. At any outside
site condition on which sample slots hit. Each hitting slot is an
independent draw conditional on that hit. Any two such slots have
expected inside intersection at least h²/m by Cauchy–Schwarz on
the m conditional inclusion probabilities. Convexity of the negative
log therefore allows c_il to be replaced by h²/m in the expected
reward. This does not require independence between sites.

For outside frequency y, write G(y) for the resulting expected
reward under Bin(t,y). The checker uses the constant pair reward
times the probability of at least two hits plus the increasing
lower bound on the pair multiplicity bonus from RadiusRegion.
Repeated samples contribute at most 66n choose(t,2)/N to the
mean upper bound since z<4 and the reward per site is at most
64+log z. Deduct this and 281 bits in each trial.

The JSON rows contain h, a multiplier, a reserved zero, and trials
(weight,t,f,W). Set z=ftw/(1000n). Under site weights y/w on
positive frequencies the expected sum of rewards is the mean of
w G(y)/y. Divide each trial's expected net score by tw, take the
positive weighted sum and add the multiplier times w/(ny)−1.
Its mean adjustment is nonpositive. Weights and multiplier use
units of 10⁻⁷. The checker verifies a strictly positive pointwise
lower bound throughout (0,1] using monotonicity of the lower gain
and the right endpoint for denominators. Thus some trial has a
distinct sample scoring above 280 bits. Markov and the union over
68 trials yield at most 68 · 2⁻²⁸⁰ < 2⁻²⁷³.

Run `python radius_reference.py` with assertions enabled. The four
mixtures have 14, 18, 17 and 19 trials. Their certified minimum
adjusted scores in millionths are 52,637, 34,818, 96,315 and 70,083.
The theorem controls very close neighbors. It leaves lists of many
more distant neighbors open, so it does not yet justify a change
to the ordinary proof prices.
