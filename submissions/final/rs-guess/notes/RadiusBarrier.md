# A limitation of the single-prefix list argument

For the three original domains, the frequency relaxation in RS130Dual
cannot certify even the first one-draw reductions at the indicated marked
agreement targets. This statement concerns the relaxation. It does not
assert existence of a bad Reed–Solomon list.

| Sites n | Dimension k | Marks m | Finite-range upper bound at X = D |
|---:|---:|---:|---:|
| 15,204,352 | 24,838 | 78,859 | 0.985729 |
| 3,801,088 | 1,556 | 4,622 | 0.892089 |
| 2,752,512 | 101 | 256 | 0.768705 |
| 15,204,352 | 24,838 | 52,605 | 0.832596 |
| 3,801,088 | 1,556 | 2,354 | 0.784115 |

The units are fractions of the rank charge. The targets are the thresholds
at the existing ticket prices. The argument allows arbitrary trial weights,
arbitrary sample size t ≥ 3, exact real logarithms, all possible pairs,
zero clipping and no repeated-label fee.

## A feasible adversarial frequency vector

Take w = floor(nk/m), p = k/w. Give w prefix sites frequency p and the
others frequency (m-k)/(n-w) ≤ p. This is sorted, has total m and prefix
mass exactly k, and has second moment at most pm ≤ k-1. It fits the wide
regime and has an admissible cutoff p. The pointwise dual, summed over
this vector, has to succeed on the band containing p. It suffices to show
that every trial earns at most its rank charge after subtracting the
normalizer. An additional strictly positive log probability charge is then
impossible. The vector need only be feasible for these scalar constraints.

## Per-site upper bounds

All logarithms are base two. Write X = -log x ≥ 0 and
D = ceil(log(2^64/(k-1))). The normalizer in PackedRS.bandCost is

    Z = 1 + choose(t,2) z (x + (k-1)/2^64)
          + g sum_{c=3}^t choose(t,c) r^c.

At occupancy c ≥ 2 the pair factor divided by Z is at most the larger of
1 and choose(c,2)/[choose(t,2)(x+(k-1)/2^64)]. A prefix star divided
by Z is at most 2^((c-1)X)/choose(t,c), by retaining just its own
summand. With a = log(t/c), the two log rewards after subtracting log Z
are thus bounded above by

    [min(X,D) - 2a]_+    and    [(c-1)X - c a]_+.

Here choose(t,c) ≥ (t/c)^c follows by comparing each factor. Occupancies
zero and one receive at most zero. Both upper bounds are increasing in c,
so use C distributed as Bin(t,p) even on the suffix.

Divide by X when X > 0. Up to D both normalized bounds increase with X.
For X ≥ D their maximum is convex in 1/X and hence bounded by the chord
between X = D and infinity. This also applies after summation. X = 0
gives no positive net score. At infinity the total normalized reward is at
most w E[(C-1)_+] ≤ w(t-1)p = (t-1)k, since Pr(C ≥ 1) ≥ p.

## The finite endpoint

At X = D let u = min(a,D/2). On c ≥ 2 the prefix can earn at most
(c-1) - cu/D after normalization, which also dominates the pair choice.
On the suffix it earns at most 1 - 2u/D. Put λ = tp, A = λ - 1 + (1-p)^t
and B = 1 - (1-p)^t - λ(1-p)^(t-1). Then A+B = E[C 1_{C≥2}].

Under the law weighted by C 1_{C≥2}, the mean occupancy is
1 + (t-1)p/(1-(1-p)^(t-1)) ≤ 2+λ, by Bernoulli's inequality applied
to (1-p)^(-(t-1)). The law conditioned just on C ≥ 2 has no larger
mean, by nonnegativity of conditional variance. As D ≥ 40,
u ≥ -log(c/t + 2^-20). Jensen therefore lower-bounds both mean losses
by L = -log(p + 2/t + 2^-20). The endpoint total is at most

    w[A - (A+B)L/D] + (n-w) B (1 - 2L/D).

For λ ≥ 32, L ≥ 6 in all five cases. Use A ≤ λ and B ≤ 1 and
32·6w > D(n-w+k) to get a strict bound below (t-1)k. For λ < 32,
run `python radius_barrier.py`. It rounds L down to quarter bits via
integer fourth powers and encloses (1-p)^t by directed rounding with
denominator 2^100. All comparisons use integers.

## Consequence for the search

An improved trial grid, narrower bands, or eliminating the clipping fee
cannot reach these targets by itself. A new argument must exclude this
frequency profile or gain extra credit on it. In particular, a useful
next test for any new rank argument is whether it can count additional
constraints on sites outside the k-mass prefix when all frequencies are
nearly equal.

## A different rank certificate

Allow the set of star sites to depend on the sampled occupancy across
the whole domain. At any chosen site with c marked labels, connect every
label other than the earliest to that earliest label. Let A_i count the
outgoing edges of label i across all chosen sites, in a common total
order. Assume the marked sites have distinct evaluation points.

**Lemma.** The rank of the star constraints is at least
sum_i min(k,A_i), with no degree bound on the number of stars containing
any label. For each label keep any min(k,A_i) outgoing rows. In a
nonzero dependence take the latest label with a nonzero outgoing
coefficient. On its block the only surviving rows are those outgoing
evaluations. At most k distinct Vandermonde rows are independent, a
contradiction. The argument works lane by lane with the same separating
space as the original certificate.

Here is a direct probabilistic application. Fix t labels in the constraint
matrix, 0 < x ≤ 1, z ≥ 0, and a weight b_c for each possible star size.
Give a specified c-subset weight b_c. Write X = -log x and

    Z = 1 + choose(t,2) z (x + (k-1)/2^64) + sum_c choose(t,c) b_c.

For any witness with a chosen set S of stars, its log score is

    X sum_i min(k,A_i) + sum_{j in S} log b_{c_j}
      + sum_{j outside S} log(1 + z choose(c_j,2))
      - n log Z - X (t-1)k.

The probability that some witness attains score at least s is at most
2^-s. To see this, expand over all star positions and choices first,
then over a single pair or no pair at every other site. Start at the
solution space after all stars, and kill a branch if the space forces
two label polynomials to be identical. Multiply each surviving branch's
weight by x for each pair rank increment. Given the earlier exposures,
a specified pair has a nonzero difference polynomial in the remaining
space, so a no-increment evaluation costs probability at most (k-1)/2^64.
The expected total weight is at most Z^n by independence. Any witness
contributes all of its marked pair choices on the other sites. Their
total rank increments cannot exceed (t-1)k minus the star rank, since
the diagonal k-dimensional subspace always survives. Apply the lemma and
Markov's inequality. There is no union bound over the sampled identities
or their order. The enumerated matrix uses abstract labels 1 through t.

### What remains

The obstruction above no longer applies because stars can be selected
by occupancy after sampling. As a diagnostic, radius_order.py uses
uniform independent other-label marks at a label's m sites. It takes
stars at occupancy at least h and evaluates the truncated binomial mean
for each A_i. The normalized reward before subtracting the rank budget,
on a coarse search, is approximately 1.080 for L0 at 78,859 marks,
0.986 for L1 at 4,622 and 0.792 for L2 at 256. At the two-draw L0 and
L1 thresholds it is only 0.855 and 0.713. A score above one on this
model is insufficient. Real lists can have correlated marks and
nonuniform frequencies. The lemma needs a worst-case lower bound, and
the smaller targets need a stronger way to charge multiple constraints.
