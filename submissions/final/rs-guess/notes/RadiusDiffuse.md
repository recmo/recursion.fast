# Diffuse marks can defeat the ordered-star certificate

This is a limitation of a counting argument, not a lower bound on
Reed–Solomon list size. The constructed incidence matrices need not be
realizable by polynomials. A new proof could exploit precisely this fact.

For **each** of the following parameter sets, the obstruction below
holds at the two-draw reduction target.

| Layer | Sites n | Dimension k | Marks m | D = ceil(log₂(2⁶⁴/(k−1))) |
|---|---:|---:|---:|---:|
| L0 | 15,204,352 | 24,838 | 52,605 | 50 |
| L1 | 3,801,088 | 1,556 | 2,354 | 54 |

## Scope and quantifiers

For every t from 2 through L = 2⁷⁷+1 fix an arbitrary subprobability
distribution on descriptions of n sites on t abstract labels. Each site
is empty, tests one specified pair, or uses a star on a specified subset
of s ≥ 2 labels. The distribution can correlate the sites arbitrarily.
It is fixed before the marks are chosen. This includes priors on
dictionaries, orders, entropy codes and mixtures of trial parameters.
One can also put an index for each t into a single prior.

There exists a family of L distinct m-subsets of the sites with all
pairwise intersections below k. For *every* t and ordered selection of
t distinct members of this family, the following generous score is
strictly below one. Set K = (t−1)k. For a description let P count pair
sites and A sum s−1 over star sites. It is compatible when every label
it names at each site marks that site. Sum over compatible descriptions

    prior(description) · 2^[D · (P + min(A,K) − K)].

Thus even choosing the sample and star positions after observing the
marks and crediting the largest possible star rank cannot produce the
needed positive log score. The result also allows up to 2¹⁶ separate
priors per t by a union bound, since the finite check includes eight
spare bits **per selected label** and the actual costs below leave
additional slack.

To see the connection with [the rank argument](RadiusBarrier.md), the
normalized pair branch has gain at most 2^min(X,D) and the star gain is
at most 2^(X min(A,K)) before the global 2^(-XK) charge. For X ≥ D
the net exponent is at most that displayed above. For 0 < X ≤ D,
concavity of the power X/D bounds the sum by the displayed score raised
to X/D, padding missing prior mass with zero. This comparison applies
to a fixed trial or a mixture of separately normalized trials by using
its component priors separately. If a mixture uses different X inside
each summand, the comparison need not hold term by term when the net
exponent is negative. The obstruction is stated for the displayed score,
or for a common X per prior. X = 0 gives no positive log gain.

## Proof by a random incidence matrix

For a fixed ordered t-tuple begin with independent Bernoulli(p) entries
where p = m/n. Conditioning every row to have sum m costs a probability
factor at most (n+1)^t, since m is a binomial mode. The conditioned
rows are independent uniform m-subsets. They have the same distribution
as the chosen tuple in a family of L independent uniform m-subsets.

For 0 ≤ w ≤ D use D min(A,K) ≤ w A + (D−w)K. Given the occupancies
c_j, the marked subsets are independent uniform subsets of those sizes.
The conditional expectation of the score is at most

    2^(-wK) ∏_j V(c_j),

where V(c) is the maximum of 1, the pair term
2^D c(c−1)/(t(t−1)), and, for 2 ≤ s ≤ c, the star terms

    2^[w(s−1)] choose(c,s)/choose(t,s).

This step uses only the total prior mass. It is valid for a joint prior
over all sites. For any b, put

    M = E[(V(C) 2^(-bC))^(1/32)],   C ~ Bin(t,p).

Apply conditional Jensen to the 1/32 power of the score, multiply
by the factor accounting for total occupancy tm on the fixed-row event,
then discard that event. By Markov, the probability of score at least
one in the fixed-row model is at most

    (n+1)^t · 2^[(btm−wK)/32] · M^n.

The checker establishes 32n log₂ M ≤ wK−btm−32·110t. For the finite
range this leaves room to union over all ordered tuples. In the tail
tm ≥ 12n, instead take w = floor(log₂(1/p)) and average directly
before conditioning. The mean is at most 2^[-wK + (D−2w)n] because
a named s-subset is present with probability p^s and 2^w p ≤ 1.
The exponent is at most −110t, checked at the first tail index and
decreasing at least as fast thereafter.

In fact (n+1)L < 2^102, and for L0 it is below 2^101. The union over
t ≥ 2 and a single prior per t costs less than sum 2^(-8t). For 2¹⁶
priors use the sharper 2^101 bound for both rows, giving a total below
sum 2^(16−9t) < 0.26. The chance of any intersection of size at least
k is below L²(3m²/(nk))^k < 1/16, by a union over k-subsets of one row.

The same family can be required to have all site frequencies within
p²/100 of p, and joint frequencies of all distinct pairs of sites within
p²/100 of m(m−1)/(n(n−1)). Hoeffding's inequality on independent rows
and Lp⁴ ≥ 10⁸ bound the additional failure probability by
2(n+n²) exp(−20000). In particular R from the covariance note is below
0.001. The diagonal contributes 1/m, and each off-diagonal correlation
is at most 0.04p by substitution. All failure probabilities sum to less
than one.

## Directed arithmetic

Run `python radius_diffuse.py` with standard Python. For L0 the program
checks each t from 2 through 3,468, for L1 through 19,376. For these
indices 2^w ≥ t, so the ratio of successive star terms
2^w(c−s)/(t−s) is at least one until s = c. Only the full star needs
to be tested. The binomial recurrence and the five square roots round
up with denominator 2⁹⁶. Above c = 64 use V(c) ≤ 2^(wc) and
(w−b)/32 ≤ 1/2. The binomial mass ratio is at most 1/4 there, so
the entire remaining series costs at most Pr[C=64] · 2³². The final
log comparison uses 42 rounds of normalization and squaring with
upward rounding. No floating-point estimates enter the test.

## Implication

The ordered-star and dictionary proofs are useful in the structured
cases they cover. For these two deeper targets, an argument that treats
arbitrary m-subsets with pairwise intersection below k as feasible and
charges at most one pair on each non-star site cannot finish by merely
improving star selection or the prior within this model. Either more
information about polynomial realizability or a different scoring
inequality is needed.
