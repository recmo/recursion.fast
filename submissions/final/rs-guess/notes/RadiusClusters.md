# Reusing a common collection of mark patterns

This extends the conditional bounds in [RadiusCovariance.md](RadiusCovariance.md).
It covers the incidence example at the end of that note. It also gives
a conditional L1 result at the threshold for 11 draws.

## Statement

Use the same random domain, distinctness on the marked support, and
list of more than 2⁷⁷ tuples as in the covariance argument. Each label
has m marks. Write p = m/n, and let M_j be the set of labels marking
site j. The thresholds are as follows.

| Layer | n | k | m | Max relative deviation of site frequencies from p | Max R | b |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 15,204,352 | 24,838 | 78,859 | 15% | 0.06 | 15 |
| L1 | 3,801,088 | 1,556 | 4,622 | 5% | 0.02 | 17 |

Suppose there is a dictionary of D = 2^b subsets of the labels, each
of relative size at most 2p, with an assignment j ↦ B_j to dictionary
entries such that M_j ⊆ B_j and

    sum_j |B_j \ M_j| ≤ m · (number of labels) / 64.

Empty entries may pad a shorter dictionary. Neither the sets nor the
assignment need to be fixed before observing the domain. For each row
separately the probability that a list satisfying these conditions and
the indicated frequency and R bounds exists is at most 2⁻²⁵⁶. The proof
does not impose the older R ≤ 0.01 condition.

## A weighted count that pays for descriptions once

Use the [ordered-star argument](RadiusBarrier.md) with the following
parameters.

| Layer | t | X | e | z |
|---|---:|---:|---:|---:|
| L0 | 610 | 49 | 7 | 2³² |
| L1 | 2,610 | 53 | 9 | 2³² |

Before exposing the domain, average the partition sum over all ordered
D by t Boolean matrices with independent bits of probability 2^(-e).
A row describes the labels present in one dictionary entry restricted
to the sampled t identities. In a star branch choose one row uniformly,
then delete each set bit independently with probability 1/64. Keep
only outputs of size at least five. Thus all the weights of specified
stars at one site sum to at most one. For each fixed dictionary the
per-site normalizer can be taken to be

    Z = 2 + choose(t,2) z (2^(-X) + (k-1)/2^64) ≤ 2^2.3.

The ordered-star proof needs only the sum of star weights for the
upper bound. It still applies when different stars of the same size
have different weights. The outer average preserves the expectation
bound. A witness uses the summand corresponding to its restricted
dictionary, so its score pays the negative log probability of that
matrix exactly once. It pays the index at every star, which accounts
for the adaptive assignment.

Sample the t labels independently with replacement. Each matrix bit
has mean at most 2p under this sampling. Independence of the bits is
needed only for the chosen prior. In expectation the matrix costs at
most D t (2pe + 2/2^e) bits, using −log₂(1−2^(-e)) ≤ 2/2^e.
For a star of size c with d deleted bits the price is at most
b + c/40 + 6d. Summing the last two terms over all sites, including
ones not used as stars, costs at most tm(1/40 + 6/64) in expectation.
This uses the dictionary approximation hypothesis directly.

## Numerical certificate

Take stars on all occupancies at least five. Other sites use pairs.
The covariance lemma applies to the actual marks before encoding.
Use the same tangent functions with the row-specific R ceiling. The
local log reward lower bound, before the matrix and edit costs, is

    32 P₂ + 33.58 P₃ + 34.58 P₄ − b Pr[C≥5] − 2.3
      + X y sum_i f_i(u_i(y)).

Here C is binomial with parameters t,y. The script
`python radius_clusters.py` uses integer intervals to lower-bound its
sum, exactly as in the covariance note. After subtracting both coding
costs and X(t−1)k the margins are 13,785,011 bits for L0 and 3,865,241
bits for L1. The expected positive score on repeated samples is at
most 30tm choose(t,2)/2⁷⁷ < 1 bit, by charging each pair site to
two marks. Thus a distinct sample attains at least 256 bits. The
probability bound follows by Markov's inequality.

## Checking the earlier clustered example

Use one row per block, containing all labels choosing that block.
There are 77 · 191 = 14,707 rows and their relative sizes are 1/191.
Each label omits at most 77 · 11 < m/64 sites. Two random marks of a
label are in the same group with probability at most 1,025/m. For
different groups, pairwise independence of block choices gives joint
frequency at most 1/191², regardless of rotation. The marginal frequencies
are at least 188/191² and at most 1/191. Consequently

    R ≤ 1,025/m + 1/(188 · (1−1/191)) < 0.019.

This fits the L0 row, even though its R exceeds 0.01. No assertion
that these incidence sets can be realized by polynomials is needed.

## Scope

Large R alone does not provide the dictionary assumed here. The proof
also leaves lists with nonuniform frequencies untreated. Applying either
threshold to all lists, or to the executable draw schedule, would require
further arguments.

## Shortening at the full 13/10/8 targets

The following is a separate conditional result. All three target
thresholds pass its arithmetic check. It requires a large sublist with a
common core and a restricted residual incidence pattern.

| Layer | n | k | m | List bits L | g | block length B | a | r |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| L0 | 15,204,352 | 24,838 | 52,605 | 77 | 6 | 1,754 | 289 | 24 |
| L1 | 3,801,088 | 1,556 | 2,354 | 77 | 5 | 260 | 1,613 | 12 |
| L2 | 2,752,512 | 101 | 256 | 76 | 3 | 19 | 10,752 | 11 |

Write h = gB, w = m−h and d = k−h. Suppose there is a sublist of size
at least 2^L/a^g satisfying all of the following.

* All its labels mark the same h positions among their m marks.
* After removing these positions the remaining sites have frequency
  either 0 or 1/a in this sublist. Thus exactly aw sites are active.
* The remaining nonempty sets of labels marking a site take at most ar
  distinct values. Each label occurs in at most r of these distinct sets.
* The positive correlation average R on the active sites, normalized by
  w², is at most ceil(w/r)/w.

As before the marked support has distinct evaluation points. For each
row the probability of such a witness is at most 2⁻²⁶⁴.

**An example of the hypotheses.** Suppose each label picks one of a
blocks in each of g+r disjoint groups, marking its entire chosen block.
The first g groups have block length B. In the remaining r groups use
lengths floor(w/r) and ceil(w/r) summing to w. Assume a list of size
greater than 2^L. Fix the modal joint choice in the first g groups by
pigeonholing. If the remaining choices are uniform and pairwise
independent in this fiber, the conditions hold. Different groups have
zero correlation, different blocks in a group have negative correlation,
and two marks belong to the same block with probability at most
ceil(w/r)/w. Pairwise independence in the fiber is an extra assumption.

### The proof

Subtract one fixed tuple in the sublist from all tuples. Every difference
vanishes on the h core points, so divide each component by the product
of their distinct linear factors. The resulting tuples are distinct of
degree below d. At each active site one can subtract and divide the
received row in the same way. This keeps all residual matches. The
core has no residual marks, and the argument still charges the
normalizer on all n sites. The existence of this new witness suffices,
so there is no union bound over the locations of the core.

| Layer | t | X | log₂ z | j | Upper bound on log₂ Z |
|---|---:|---:|---:|---:|---:|
| L0 | 954 | 50 | 31 | −1 | 1.65 |
| L1 | 4,678 | 56 | 30 | −3 | 0.54 |
| L2 | 30,106 | 58 | 29 | −2 | 1.42 |

Index the residual sets in a dictionary with ar slots. Use the uniform
prior on each label's column of weight at most r. Its total description
cost is bounded by

    t ceil(log₂(sum_{l=0}^r choose(ar,l))).

For each star choose a dictionary entry with weight 2^j/(ar) and drop
outputs of size below five. There is no edit cost. Count all pairs at
sites of occupancy two through four, as before. The normalizer is

    Z = 1 + 2^j + choose(t,2) z (2^(-X) + (d−1)/2^64).

Conditional on the current label, the outgoing count has constant mean
w u_i(1/a). In the covariance argument the standard deviations for all
sites are now identical, so replace 1/4 by u_i(1−u_i). This bounds its
variance by w ceil(w/r) u_i(1−u_i). Apply

    E min(d,A) ≥ (d + E A − sqrt((d−E A)² + Var A))/2

and also min(d,A) ≥ d A/w. The checker uses the larger bound.

Sample with replacement. To repair duplicate labels, remove all marks
of each duplicate occurrence and give that slot a distinct unused
tuple. For one deleted mark a star may cease to qualify, losing at
most four outgoing rows at occupancy five. A larger star loses at most
one outgoing row, since removing the earliest label makes just its
successor lose an outgoing edge. The rank lower bound can therefore
decrease by at most four. The local log reward can decrease by at most
60 bits. A disappearing star changes a negative weight to a nonnegative
pair reward. A surviving star still has its dictionary entry, with
deleted slots zeroed. The prior price bound remains valid. The expected
repair cost is at most

    choose(t,2) a^g w (4X + 60) / 2^L.

The score used here takes the weight of the specified dictionary row,
even if several rows coincide. Running `python radius_shortening.py`
gives respective margins of 45,135,000, 7,633,329 and 3,456,622 bits
after all charges. Thus a repaired sample of score at least 264 exists
whenever the stated structure exists. The partition bound proves the claim.

The chief unresolved case for this approach is a diffuse list with no
large common core. Nothing in the degree bound compels a list to have
the block structure above. These calculations cannot justify deploying
the reduced opening counts.
