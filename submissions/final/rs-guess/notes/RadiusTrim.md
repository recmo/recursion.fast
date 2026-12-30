# Trimming redundant incidences after two earlier matches

This applies the [dimension bound](RadiusDimension.md) to prove two
conditional one-draw improvements. Unlike the derivative criterion,
neither result assumes a rank lower bound. Unlike the earlier covariance
test, neither assumes a dictionary or an estimate of the average
correlation. L0 uses only the ordinary pairwise degree bound in addition
to flat frequencies.

| Layer | Sites n | Dimension k | Marks m | Pairwise overlap limit H |
|---|---:|---:|---:|---:|
| L0 | 15,204,352 | 24,838 | 78,859 | 24,837 |
| L1 | 3,801,088 | 1,556 | 4,622 | 220 |

For each row, except with probability at most 2⁻²⁶⁴ over independent
uniform evaluation draws from a set of 2⁶⁴ distinct elements, the
following marked list cannot exist. It contains L > 2⁷⁷ distinct tuples
of polynomials of degree below k, each with m chosen marks against the
same table. The marked support has distinct evaluation points. Every two
different labels share at most H marks and the fraction p_j marking each
site satisfies 0.95 m/n ≤ p_j ≤ 1.05 m/n. The table and marks can be
chosen after sampling. In L0, H follows by taking a nonzero component of
the difference of the tuples and counting its roots. The corresponding
degree bound in L1 gives only 1,555. The smaller L1 limit is additional.

## Counting one ordered sample

Order t sampled labels. Keep the first two hits at each site of occupancy
at least two and discard singletons. Write s for the number of such
multiply hit sites, and a_i for the number of sites at which label i
is a third or later hit. Define

    K = (t−1)k,   B = sum_i min(k,a_i),   T = sum_i a_i.

For each i keep **any** min(k,a_i) of its late hits. All choices preserve
the first two hits, hence they preserve s and B. Each resulting pattern
has 2s+B marks. By the order criterion in RadiusDimension, its realization
locus has codimension at least c = s+B−K. In particular this counts a
site once even if it supplies several later interpolations. The second
hit makes the location algebraic. Each retained later hit saves one
polynomial coefficient.

There are at least 2^[β(T−B)] distinct resulting patterns. For k ≤ a ≤ m
the function log₂ choose(a,k) is concave on the integers, as the ratio
of successive binomial coefficients decreases. The chord between k and
m proves the claim when β(m−k) ≤ log₂ choose(m,k). Multiply the counts
for the different labels. This multiplicity is useful even though all
the patterns arose from the same witness.

Take F ≤ 64 − log₂(W+k), G ≥ log₂(1+k/W), A ≥ log₂ J and
P ≥ nt log₂(1+1/J). For each possible trimmed pattern of weight l use
the prior mass 2^(-Al−P), allowing the total mass to be below
one. Summing over all Boolean matrices costs at most
one. The random variable that sums, over realized trimmed patterns,

    2^[Fc − GK − log₂(K+1) − Al − P]

has expectation at most one by the fixed-pattern probability bound in
RadiusDimension. Here c is computed from each trimmed pattern itself.
For c ≤ 0 the trivial probability bound suffices. For each distinct
ordered sample the logarithm of this random variable is at least

    score = (F−2A)s + (F−A−β)B + βT − (F+G)K − log₂(K+1) − P.

There is no union bound over the sampled identities. A single sample
with score at least 264 suffices, by Markov.

## Bounding the expected clipping loss

Sample with replacement. Conditional on the current label's mark set U,
the probability that a given mark is late after i earlier labels is
u_i(y) = Pr[Bin(i,y) ≥ 2] at a site with frequency y. Write v_j =
u_i(p_j)(1−u_i(p_j)). Let q_jl be the fraction of labels marking both
sites. The positive part of the correlation between the two indicators
of a single label is at most q_jl / sqrt(p_j p_l), since q_jl is at
most min(p_j,p_l). The product expansion and negative correlation
argument in [RadiusCovariance](RadiusCovariance.md) therefore bound
the conditional covariance of the two late indicators by

    q_jl sqrt((v_j/p_j)(v_l/p_l)).

Apply the arithmetic-geometric mean inequality before summing over U.
The conditional variance of a_i is at most

    sum_{j in U} (v_j/p_j) sum_{l in U} q_jl
      ≤ sum_{j in U} (v_j/p_j) (H p_j + m/L).

The last inequality separates the current label from every other
label in the overlap count. With E_* denoting the site weights p_j/m,
averaging gives a variance contribution at most
mH E_* v_j + mn/L. Jensen on the conditional mean gives

    E[(a_i−k)²] ≤ E_*[(m u_i−k)² + mH u_i(1−u_i)] + mn/L.

For each i = 1,...,t−1 choose a positive tangent parameter d_i. Since
n/L ≤ m/10¹⁴, the expected B is at least E_* sum_i f_i(u_i), where

    f_i(u) = (mu+k)/2 − d_i/4
             − ((mu−k)² + mH u(1−u) + m²/10¹⁴)/(4d_i).

This follows from |v| ≤ d_i/2 + v²/(2d_i). The quadratic is concave
after applying the minus sign because H ≤ m. Thus endpoint evaluations
give lower bounds on intervals.

## Reproduction and score

Run `python radius_trim.py` from this directory. The parameters are

| Layer | t | W | J | β | Lower bound on expected score in bits |
|---|---:|---:|---:|---:|---:|
| L0 | 646 | 56,000 | 242 | 1.31 | 768,253 |
| L1 | 2,591 | 3,050 | 1,024 | 1.38 | 1,337,887 |

The program uses T = tm − 2s − (number of singletons). For each site
frequency interval, it lower-bounds the probability of at least two
hits at the left endpoint and upper-bounds singleton probability at the
right endpoint. The latter is decreasing throughout because the minimum
frequency exceeds 1/t. It uses the actual frequency weight y/m for the
rank term, choosing the endpoint according to its sign. A linear term
in y−m/n has zero sum and is subtracted before taking the minimum
over 256 intervals. All arithmetic rounds outwards, including the
binomial recurrence, square-root tangents and logarithms.

The score expression is defined even with repeated identities and is
at most 100tm using s ≤ tm/2, B ≤ tm, T ≤ tm, F ≤ 64 and β ≤ 2.
Repeated samples contribute less than one bit to its mean upper bound
since 100tm choose(t,2) < 2⁷⁷. Consequently some distinct sample
attains 264 bits in each case.

This leaves arbitrary site-frequency profiles, larger L1 overlaps, and
the deeper draw reductions unresolved. The proof does not establish
that the actual list admits a choice of marks satisfying its hypotheses.
