# Counting the labels determined by a description

Use the random domain of [RadiusStress](RadiusStress.md).
The n locations are independent and uniform in a set of 2⁶⁴
distinct field elements. Labels are distinct polynomial tuples of
degree below k with m marks each against a common table, with
distinct locations on the union of marks. All choices of table,
labels and marks may follow the draws.

## The counting rule

Fix such a list of M labels and order t distinct members uniformly.
Each description names hits on abstract slots. If a slot names at
least k sites then at most one label in the list can realize that
slot. Indeed two agreeing there agree in every polynomial by
interpolation. This holds even for pair tests that never transmit
a table value, since we count only descriptions obtained from
marks on the fixed common table.

Let g(H) count these slots in description H and w(H) ≥ 0 be its
weight. For a sample S use a set D(S) of distinct compatible
descriptions. A single H can occur for at most M^(t−g(H)) ordered
samples. Hence the total weight over distinct realized descriptions
is at least

    ((M)_t / M^t) E_S Σ_{H∈D(S)} M^g(H) w(H),                  (1)

where (M)_t is the falling factorial. Taking logs gives at least
the expected log of the inner sum plus the log prefactor. One may
average over any additional choices of D(S) made after fixing S.
For 2t ≤ M the log prefactor is at least −4 binom(t,2)/M by
log₂(1−x) ≥ −4x for 0 ≤ x ≤ 1/2. If every slot is identified the
combined multiplier is simply (M)_t.

## Forcing dependencies on all three balanced layers

The list caps remain 2⁷⁷ on L0 and L1 and 2⁷⁶ on L2. Write
p=m/n and let δ bound the mean intersection of two independent
uniform labels, including repeats, by (1+δ)m²/n. Equivalently
Σ_j (y_j−p)² ≤ δ n p² for the site frequencies y_j.

For each row, every offending list above the cap satisfying that
overlap condition forces a sample of t distinct labels with a
realization family as in [RadiusQuadratic](RadiusQuadratic.md)
satisfying

    d ≥ (K−T)₊ + A.

Here d is the transcendence degree of the anchored coefficients,
K=(t−1)k, and T is the total number of hits beyond the first two
at each site. Thus at least A independent dependencies are needed
even after keeping only min(T,K) of the test rows. The additional
quadratic restrictions of that note apply on the same family.
The combined exception over the twelve rows is at most 12 · 2⁻²⁸⁰.

| Layout | Layer | n | k | m | δ | t | A |
|---|---|---:|---:|---:|---:|---:|---:|
| Balanced | L0 | 14,155,776 | 21,734 | 48,902 | .02 | 932 | 2,350,000 |
| Balanced | L1 | 4,980,736 | 1,362 | 3,065 | .02 | 5,185 | 410,000 |
| Balanced | L2 | 2,490,368 | 101 | 228 | .02 | 34,730 | 13,000 |
| Larger middle | L0 | 13,893,632 | 21,734 | 47,815 | .02 | 961 | 2,180,000 |
| Larger middle | L1 | 5,373,952 | 1,362 | 3,269 | .02 | 4,898 | 590,000 |
| Larger middle | L2 | 2,752,512 | 101 | 253 | .02 | 30,900 | 155,000 |
| Balanced | L0 | 14,155,776 | 21,734 | 48,902 | .40 | 776 | 610,000 |
| Balanced | L1 | 4,980,736 | 1,362 | 3,065 | .20 | 4,743 | 100,000 |
| Balanced | L2 | 2,490,368 | 101 | 228 | .03 | 34,540 | 4,100 |
| Fresh | L0 | 12,582,912 | 24,838 | 66,684 | .60 | 398 | 1,100,000 |
| Fresh | L1 | 6,029,312 | 1,556 | 3,924 | .40 | 3,675 | 140,000 |
| Fresh | L2 | 2,490,368 | 101 | 238 | .10 | 30,512 | 9,000 |

The last three m values are the individual mandatory-work boundaries
in [RadiusFresh](RadiusFresh.md). They are separate tests.

### Proof of the score

Use one mask per sample, keeping all hits where there are at least
two. Let s count such sites and h their total hits, so T=h−2s.
The other tm−h hits are absent. A slot not identified loses at
least m−k+1 marks, hence

    g ≥ t − (tm−h)/(m−k+1).

Use the prior P from RadiusStress, assigning weight e to empty
sites and p^c (1−p)^(t−c) to each specified mask of size c≥2,
dividing each site's weight by an upper bound Z on their sum.
Use W=floor(1.7k), F a lower bound for log₂(2⁶⁴/(k+W)) and
G an upper bound for log₂(1+k/W). Set D(H)=(K−T)₊+A.
Count only realized masks for which every family through the
observed evaluation vector in projected closure has d < D(H).
By [RadiusForce](RadiusForce.md) the probability of this event
for fixed H is at most

    (K+1) 2^[GK−F(s−D(H))].

Indeed the s locations are algebraic over the coefficients, so
the projected dimension is at most n−s+D(H)−1. When D(H)≥s
the stated bound is trivial. Weight each such mask by P divided
by this bound. Their total has expectation at most one.

If no sample gives the claimed family, (1) applies to every sample.
Writing b₀ for the log cap, it suffices to show for independent
sampling with replacement that

    E [a s + b h + fee − F(K−T)₊] ≥ F A,

    a = F − log₂ e + t log₂(1−p),
    b = log₂(p/(1−p)) + b₀/(m−k+1),
    fee = n log₂(e/Z) − GK − log₂(K+1) − 281
          + b₀ t − b₀ tm/(m−k+1).

Conditioning on no repeats gives the uniform distinct sample.
The log score before the reserve is at most 64n+b₀t since P≤1.
The check binom(t,2)(64n+b₀t+4) < 2^b₀ pays for the repeated
part of the mean and the log prefactor in (1). In detail the
conditional score before the reserve and after subtracting FA
is at least (281−r(64n+b₀t))/(1−r) for repeat probability r.
This exceeds 280 plus the prefactor debit since
4 binom(t,2)/M < 1 and binom(t,2)(64n+b₀t+4)/M < 1 for the
rows here. Markov's inequality finishes the proof.

### Joint curvature bound

Changing one label changes T by at most m. Thus Var T ≤ tm²/4
by the martingale difference bound of RadiusStress. For X=K−E T
the shortfall term satisfies

    F E(K−T)₊ ≤ F (X+√(X²+tm²/4))/2
              = max_{0≤λ≤F} [λX + m√(tλ(F−λ))/2].

The equality follows by optimizing over a semicircle. This lets
us bound the two occupancy statistics together. Put

    H(y) = 1−(1−y)^(t−1)(1+(t−1)y),
    M(y) = ty(1−(1−y)^(t−1)),
    f(y) = (a−2λ) H(y) + (b+λ) M(y).

For fixed λ the mean before the square root penalty is bounded
below by fee−λK+Σ_j f(y_j). Direct differentiation gives

    f''(y) = t(t−1)(1−y)^(t−3)(C−By),
    C = a+2b > 0,      B = (t−1)a+tb−(t−2)λ.

If B≤C the function is convex. Otherwise the most negative
second derivative is at y₀=(B+(t−3)C)/((t−2)B). There
By₀−C=(B−C)/(t−2). Taylor expansion at p cancels the linear
terms in the site sum, leaving n f(p) minus at most
δ n p² max(0,−min f'')/2. This lower bound is concave in λ
since the debit is a maximum of affine functions. Split [0,F]
into 2,048 intervals. Take the smaller endpoint bound in each,
then subtract the largest square root penalty there.

Run `python radius_identity.py` with assertions enabled. Logs
are rounded down in units of 2⁻²⁴. Powers are rounded up at
scale 10³², with error below two units per leaf in the expanded
multiplication tree. Thus 2t units bracket the miss probability
and 4t² units the empty probability including its last rounding.
Use the upper empty weight and Z=1+4t²/10³².

## Unconditional L2 application

Apply (1) directly in the [RadiusCut](RadiusCut.md) proof.
Here n=2,490,368, k=101 and m=568 at cap 2⁷⁶. There is **no
overlap assumption** for this application. Use u=4, ρ=1.334,
ε=.1055, λ=.3341 and β=.811 in that note's notation.

Consider the maximizing sublist of size M≥N. Couple independent
sampling to the uniform distinct sample of (1). When an identity
has already been assigned, replace it by a uniform unused one.
The next assigned identity is uniform among the unused labels
conditional on the past, and the expected number of replacements
is at most binom(t,2)/N. All the identification gains below are
applied within one fixed trial and one fixed rounding of its
prefix, before averaging. No comparison across different realized
tables is needed.

* **Interpolation trials.** Every slot names k inside sites,
  so add t log₂(N−t) to the lower score of
  [RadiusBasis](RadiusBasis.md), using (M)_t ≥ (N−t)^t.
  The k-subset multiplicity and sampling repair cost remain valid.
* **Trimmed trials.** Use s and T before trimming as in
  [RadiusBlend](RadiusBlend.md). Whenever a slot had k hits on
  multiply occupied sites, every allowed trimming leaves it at
  least k. Only third and later hits can be removed, and when
  any are removed at least k such hits remain on that slot.
  Thus t−(tm−h)/(m−k+1) still lower-bounds g for h=2s+T.
  Take γ equal to log₂ N divided by m−k+1, rounded down as in
  the checker. The gain is at least γ[h−t(k−1)], including
  when this right side is negative. Replacing a duplicate can
  be charged by deleting its old marks first. Each deletion
  reduces h by at most two and adding marks cannot decrease h.
  The baseline score also has nonnegative coefficients for
  s, the trimmed late count and h. Add to its expectation

      γ [E h − t(k−1)] − (2mγ+4) binom(t,2)/N.

  The last 4 pays for the falling factorial in (1). The checker
  uses the same directed binomial hit bound as for the β h term.
* **Prefix trials.** Leave the score unchanged. One compatible
  pair need not determine either of its labels.

In these two improved trials the random variable remains the
prior-weighted sum over distinct realized descriptions divided
by their respective probability bounds. It has expectation at
most one. Formula (1) lower-bounds that same sum, so the existing
280-bit reserve and frequency duals suffice.

| Width | N | Bands | Trials |
|---|---:|---:|---:|
| Narrow | 204,464,964 | 31 | 76 |
| Wide | 3,271,439,452 | 71 | 398 |

All 102 directed band bounds are positive after the reserve.
The smallest normalized bound exceeds .08921. As a sensitivity
check, removing only the interpolation identity credit in the
wide band [892348,921645] in units of 10⁻⁸ changes its checked
lower bound from .09391 or higher to −.08068 approximately.
Thus the new term matters for these specific trial weights.

Except with probability at most 474 · 2⁻²⁸⁰, every marked list
at 568 matches has size at most 2⁷⁶. Combining with L0 and L1
from RadiusFresh and RadiusMove gives a total of 1,759 trials.
Adding the three repeat allowances gives a failure bound below
4 · 2⁻²⁶⁴. The L2 marked error radius increases from 99.97631%
to 99.97719%.

## Modeled size and search

Keep 15/11/9 draws, 20 extra positions, 16,568 fixed bytes and
71,827,453 commitment permutations. The L2 ticket threshold is
21,995,434,946,055. The minimum widths stay at 231/230/233 bits.
In the independent geometric model, the chance of more than
28.3 million mandatory trials is below .00003543 and the nonce
exhaustion bound stays below 2.54 · 10⁻³⁵. The individual
one-draw boundaries become 66,771, 3,931 and 238 marks.

For the two 50,000-sample holdouts use the same training, seeds
and aggregation as RadiusFresh.

| Windows | Mean bytes | Mean trials | Higher p99 trials |
|---:|---:|---:|---:|
| 20 | 35,220.28 | 19.023 M | 23.883 M |
| 22 | 35,193.44 | 20.534 M | 25.038 M |
| 23 | 35,180.00 | 21.268 M | 25.807 M |
| 24 | 35,168.06 | 22.003 M | 26.499 M |
| 25 | 35,156.05 | 22.712 M | 27.286 M |
| 26 | 35,145.88 | 23.442 M | 28.307 M |

With the two extra 200,000-sample holdouts at 25 windows the mean
is 35,156.14 bytes and the higher p99 is 27.281 M. At the same
23 windows as the conservative previous comparison, the mean
saves 25.02 bytes and both workload measures fall. At 25 windows
the original holdouts average 2,388.05 bytes above 32 KiB.
No holdout reached that target. Search count and commitment work
cannot establish actual verifier or secure-step timings.

Run in this directory with assertions enabled.

    python radius_identity.py
    python radius_blend.py 0 --fresh
    python radius_blend.py 1 --move
    python radius_blend.py 2 --identity
    python radius_move.py --identity
    python radius_move.py --identity --extra
