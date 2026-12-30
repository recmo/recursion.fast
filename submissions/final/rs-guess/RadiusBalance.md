# A sampling alternative for arbitrary lists

Use the [13/10/8 domains and mark targets](RadiusHarmonic.md).
For every finite list with more than 2⁴⁸ labels, at least one of the
following holds, except on a common event of probability below 2⁻²⁸³.

* Some sample in the size range has T ≥ K and a full scalar solution
  component as in [the fiber argument](RadiusFiber.md). It contains
  the whole fixed-location kernel. The dimension in the table is a
  lower bound **after subtracting** the dimension of that kernel.
* A prefix of fewer than t₀ distinct labels determines weights in
  [0,1] depending only on whether each site was hit zero, once or
  at least twice. All but fewer than 2⁴⁸ labels have mean weight
  on their m marks above the domain mean by more than λ.

Here t₀ is the first sample size. The last two columns apply to the
separate frequency tests below.

| Layer | m | Sample sizes | Dimension | λ | δ | ε |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 45,000 | 1,180–1,327 | 160,905 | .114 | .153 | .219 |
| L1 | 3,180 | 5,690–6,457 | 78,808 | .079 | .107 | .161 |
| L2 | 230 | 36,500–40,643 | 25,293 | .027 | .037 | .055 |

**One set suffices for half the labels outside the exceptions.**
The weights below have at most three levels, including zero as a
possible level. With minimum zero and maximum one on the three
classes they are a convex combination of two nested set indicators.
The larger set consists of all sites except those hit exactly once
when h < d below, and of the marked union otherwise. The smaller
set consists of sites hit at least twice, with ties allowed.
Each qualifying label therefore puts more than |R|/n + λ of its
marks in at least one of these sets R. Choose the more popular set.

There is also a direct sufficient test for the first alternative.
Take **any** probability law on the labels whose atoms are at most
2⁻⁴⁷. Write yⱼ for the probability of marking j, p = m/n, rⱼ = yⱼ/p.
It suffices that either of the following holds, averaging over sites,

    mean (1−rⱼ)₊ ≤ δ,
    mean [rⱼ² − (rⱼ−b)₊²] ≤ 1+ε.                              (1)

Here b = B/(200a) from the next table, between 1.38 and 1.43.
In particular mean pair intersection at most (1+ε)m²/n suffices,
including two independent draws of the same label. The subtraction
in (1) allows much larger frequencies on individual sites.

The second test also gives a [prefix with many repeated marks](#a-prefix-with-many-repeated-marks)
if the component conclusion fails. It controls the number of hits
that can be charged to any one site.

## Greedy sampling with three site classes

Write q = 1−p. After a prefix, value each site by its probability
of reaching two hits if the remaining steps were independent
Bernoulli trials of parameter p there. These are formal values.
No common random label with uniform site marginals is required.
With i steps left the values for zero, one and two or more hits are

    Fᵢ = 1−qⁱ−ipqⁱ⁻¹,     1−qⁱ,     1.

Set F₀ = 0. Initially the mean is Fₜ₀. At the end it is s/n.
With h+1 steps left, the gain from a hit over a miss at the next
step, evaluated with h steps remaining, is respectively

    G = hpqʰ⁻¹,     qʰ,     0

with the first gain zero at h = 0. Let Mₕ be the largest of the
three and use weights v = 1−G/Mₕ. The previous value is the miss
value plus pG by the Bernoulli recursion. Thus the exact change in
mean value when choosing a label is

    −p Mₕ (mean v on its marks − mean v on the domain).

Suppose no prefix gives the second alternative. At each step choose
any 2⁴⁷ unused labels for which the parenthesis is at most λ,
then sample uniformly among them. There are at least 2⁴⁸−t₀ ≥ 2⁴⁷
choices. Every resulting prefix
of length t₀ has

    s/n ≥ Fₜ₀ − λ (Fₜ₀ + dpqᵈ⁻¹),     d = ⌈q/p⌉.

Indeed for h < d sum p qʰ to get 1−qᵈ. For h ≥ d sum
p Mₕ = Fₕ₊₁−Fₕ to get Fₜ₀−F_d. The displayed lower bound meets
the required mean in the next table. This proves the prefix test
using only a finite sum and a comparison of integer powers.

## Two polynomial bounds

Let t₀ be the first sample size, a = (t₀−1)p, x = (t₀−1)yⱼ.
The probability of two or more hits in t₀ independent draws is
1−(1+x)(1−yⱼ)^(t₀−1). By the binomial series for the reciprocal it
is at least

    P(x) = 1 − (1+x)/Σ_{i=0}^{20} xⁱ/i!.

Indeed the coefficient of yⁱ in (1−y)^(1−t₀) is at least
(t₀−1)ⁱ/i!, and y = 1 follows separately. P is nondecreasing by
differentiation. The following two minorants for P use the row constants.

    (H − S (1−x/a)₊)/1000,
    (Bz − 100z² − D)/A,       z = min(x,B/200).

| Layer | H | S | B | D | A | Required mean |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 906 | 945 | 1100 | 284 | 2840 | .761 |
| L1 | 858 | 905 | 980 | 294 | 2240 | .761 |
| L2 | 829 | 880 | 895 | 306 | 1857 | .796 |

For each polynomial part g, check nonnegativity of

    (1−g(x)) Σ_{i=0}^{20} xⁱ/i! − (1+x)

up to its breakpoint, splitting at 1 and 3. On [l,r] substitute
x = (l+ru)/(1+u) and clear the denominator. Every coefficient is
nonnegative, which proves the bound for u ≥ 0 and at the limiting
endpoint. Monotonicity then covers the constant part. This is a fixed
polynomial identity check. Averaging the first line gives at least
(H−Sδ)/1000. For the second use mean x = a and complete the square
at the breakpoint to get at least (Ba−100a²(1+ε)−D)/A. Both meet
the required mean.

## Count prefixes under adaptive sampling

Use the stopping rule in [§4 of the rank test](RadiusPivot.md).
Write c for the required mean less .001 and t₁ for the last sample
size. Continue the greedy sample with any 2⁴⁷ unused choices per step
to t₁, or draw t₁ iid labels with the law in (1). In either case
each conditional atom is at most 2⁻⁴⁷. The event s ≥ cn at
t₀ has probability at least .001 since s ≤ n. Repeated labels have
probability at most binom(t₁,2) 2⁻⁴⁷ < 1/4096. On the surviving event
stop at the first t ≥ t₀ with T ≥ K. The deterministic argument gives

    s ≥ cn at t₀,      s ≥ (t−1)(m−k)+k−n for t > t₀.

One stopping size receives probability at least 2⁻²⁹. Use the original
prefix probabilities without conditioning on success.
For a record of branch dimension h at least

    g = (2s+K−h−t(k−1))/(m−k+1)

slots are identified by interpolation against the common table.
For fixed t and record these slots and their labels are fixed, if
realizable. Thus the probability of all compatible prefixes is at
most 2^(−47g). For each specified slot condition on its entire past
and apply the atom bound. Induct over the specified slots. Stopping
and distinctness only restrict this event further.

Apply the bad-record count of the fiber argument with
η = 47/(m−k+1), γ = log₂(t/3)−η and dimension target Dₜ equal
to 118t, 11.5t or .55t respectively. For clarity, if every prefix
fails the component bound, assign it one bad record. The total
weighted count at that size is at least the sum over assigned
prefixes of their probabilities times 2^(47g) times the record
weight. No record contributes more than its weight. As before the
terms in h cancel. The resulting exponent above the prefix log
probability is at least

    s log₂(36Q/(41.2 k t²)) − K log₂(t/3) − n log₂ 5
      + η(2s+K−t(k−1)) − 64Dₜ.

It exceeds 360 at both endpoints using the displayed bounds on s.
The late lower bound on s at t₀ is at least cn. After substituting
that affine lower bound the score is concave as in §4. Consequently
the sum would exceed 2³⁰⁰, excluded except with probability at most
2⁻³⁰⁰ per size. There are fewer than 2¹⁷ sizes across all layers.
The dimension floors follow from 64Dₜ/(64−γ) at t₀. All record
weights were fixed independently of the law, so this argument works
simultaneously for all laws, tables and lists.

The frequency test also recovers the larger gap δ for unrestricted
weights. If the dimension conclusion fails, every capped law in (1)
has mean (1−rⱼ)₊ > δ. This equals the maximum expected weight excess
over site subsets, by selecting sites with rⱼ > 1. Apply finite minimax
to uniform 2⁴⁷-subsets of labels against site subsets. Every mixture
of the former is a capped law, and the minimum is attained. The
resulting mixture of site subsets gives weights with excess above
δ for all but fewer than 2⁴⁷ labels, since otherwise their uniform
law contradicts the guarantee.

## A prefix with many repeated marks

Suppose the dimension conclusion fails. There is a group of i < T
distinct labels such that **all but fewer than 2⁴⁸ labels** with
mark sets A satisfy, writing cⱼ for the group hit counts,

    Σ_{j in A} min(cⱼ,L) > m (3 + (1+ε/8) ip).                (2)

This is a separate group from the three-class prefix. Even removing
three hits independently at each site leaves more than (1+ε/8)
times the uniform benchmark i m²/n for the total intersection.
The last column counts distinct marks per qualifying label that
already have at least three hits in the group.

| Layer | T = ⌈8/(εp)⌉ | L = ⌈bTp⌉ | At least three hits |
|---|---:|---:|---:|
| L0 | 10,853 | 51 | 919 |
| L1 | 81,924 | 71 | 47 |
| L2 | 1,657,828 | 204 | 2 |

Indeed r such marks give a sum at most 2m+(L−2)r, so r > m/(L−2).

**Proof.** If no such group exists, start empty. At each size
i < T choose uniformly from any 2⁴⁷ unused labels failing (2).
There are enough since T < 2⁴⁷. Put

    H(x) = x² − (x−L)₊².

This function is convex, with H(c+1)−H(c) ≤ 1+2 min(c,L).
Adding the inequalities for the T choices gives on every path

    Σⱼ H(cⱼ) ≤ mT [7 + (1+ε/8)(T−1)p] ≤ (1+ε)n(Tp)².

The last step uses 7 ≤ 7εTp/8. Now draw a random path and
return a uniformly chosen label along it. Each atom of this law
is at most 2⁻⁴⁷ by conditioning on each preceding prefix. Its
site frequencies are yⱼ = E cⱼ/T. Convexity and L ≥ bTp give

    rⱼ² − (rⱼ−b)₊² ≤ H(E cⱼ)/(Tp)² ≤ E H(cⱼ)/(Tp)².

Averaging proves the second test in (1), a contradiction. Only the
mixture over paths needs the atom bound. A single path would have
too few labels to apply (1).

Run `python radius_balance.py` for the integer powers, polynomial
coefficients and endpoint checks. For formalization the three-class
alternative needs neither minimax nor the polynomial bounds. Its
only sampling input to the record count is the conditional atom
bound. Equivalently, count leaves of a tree with 2⁴⁷ children per
node. Fixing g′ slot labels leaves at most (2⁴⁷)^(t₁−g′) leaves by
induction on depth. Excluding both alternatives at the list caps
remains open.
