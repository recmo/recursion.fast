# A mean intersection bound without a restriction on the union

Use the [13/10/8 domains, labels and marked agreements](RadiusHarmonic.md).
For a finite family of size N let yⱼ be the fraction marking site j.
The mean intersection of two independent uniform labels, including
the diagonal, is μ = Σ yⱼ². Except with probability below 2⁻²⁹³ in
total, **every** such family of at least the indicated size satisfies
μ < k−δ. The sites, table, family and marks can follow the draws.

| Layer | m | Minimum N | δ | Mean below | V |
|---|---:|---:|---:|---:|---:|
| L0 | 45,000 | 2³² | 400 | 24,438 | 1,740 |
| L1 | 3,180 | 2³² | 23 | 1,533 | 115 |
| L2 | 230 | 2³² | 2.2 | 98.8 | — |
| L2 | 230 | 2⁵³ | 4.7 | 96.3 | — |
| L2 | 230 | 2⁶⁷ | 6.4 | 94.6 | — |
| L2 | 230 | 2⁷⁶ | 7.5 | 93.5 | — |
| L2 | 230 | 2¹¹⁶ | 9.5 | 91.5 | — |

[Section 3](#3-short-polynomials-with-129-more-marks-than-coefficients)
also excludes concentration in small regions regardless of mean
intersection. The [optional transfer](#optional-transfer-for-h-below-91)
gives 88.7 at 116 bits and 83.8 at 156 bits.

On L0 and L1 suppose μ ≥ k−δ. First bound v = Σ yⱼ²(1−yⱼ), the expected number
of marks shared by two iid labels but missed by a third. The key
step is to recover some of the roots of the inside polynomials
from the equations at outside sites. The counting argument
allows a new group of roots at each step of an ordered sample.
Small v reduces both the description cost and the number of repeated
outside marks. L2 uses a separate argument in §3. It splits a family
by a single site and shortens at common roots.

## 1. Five labels force v < V

### Counting any ordered sample

Take one reference and r other distinct labels. Subtract the
reference. On its m marks record which of the r differences vanish,
including unmarked agreements. Let aᵢ be their respective zero
counts, dᵢ = k−aᵢ ≥ 1 and g the number of common zeros on these
marks. Record g and the locations and membership patterns for
the **active** inside sites, those with both a zero and a nonzero
difference. At each outside site with two or more marks among the
r labels record the set of marking labels. Call this the mask.

After dividing out all g common root factors, difference i is
uᵢ times the product of its active root factors, with deg uᵢ < dᵢ.
We need not identify the common roots. The reduced polynomials
are nonzero and distinct, agree at the required outside sites
and have exactly the specified zeros on the active sites.

It suffices to find scalar coefficients in the base field.
All equalities on the uᵢ are linear. For each required nonvanishing
some coordinate of the tuple solution witnesses it over an extension.
By row reduction its failure thus cuts out a proper subspace of
the base-field solution space. We require rm+r+binom(r,2) < Q,
so these subspaces cannot cover it.

Process the r labels in any fixed order. Allocate each active
inside site to the first label whose membership differs from
that of the first label. Write αᵢ for the number changing from
absent to present at i and βᵢ for those changing from present to
absent. At outside sites let sᵢ count second hits and bᵢ third or
later hits at step i. Set

    lᵢ = min(bᵢ, dᵢ+αᵢ+βᵢ).

For this mask the probability of a separating realization at
distinct recorded points is at most

    Q^(Σ dᵢ) (k/Q)^(Σ (sᵢ+lᵢ)).                              (1)

Here is a finite counting proof of the interpolation step in
[RadiusHybrid](notes/RadiusHybrid.md). At each prefix divide the
processed polynomials by the root factors common to that prefix.
Their normalized forms involve only already allocated locations.
At step i the earlier normalized polynomials acquire the product
of the βᵢ new factors. The new polynomial is uᵢ times its already
allocated factors and the αᵢ new ones.

Reserve min(lᵢ,αᵢ+βᵢ) of the newly allocated sites in a fixed order
and expose the rest. Let a,b count reserved sites of the two kinds.
At lᵢ chosen late hits the locations are already known from their
second hits. Dividing by known nonzero factors prescribes values
of U/D there, where U is uᵢ times the a reserved numerator factors
and D the monic product of the b reserved denominator factors.
Exact inside membership makes U,D coprime.

The lᵢ linear equations on the dᵢ+a+b coefficients have rank lᵢ
whenever there is a valid solution. At any such solution the map

    (p,q) ↦ pD−Uq,       deg p < dᵢ+a,    deg q < b,

is injective by coprimality, hence onto the polynomials of degree
below dᵢ+a+b. Evaluation at lᵢ distinct points is surjective since
lᵢ ≤ dᵢ+a+b. Dividing there by D gives precisely the linear parts
of the equations with D monic. Thus there are at most
Q^(dᵢ+a+b−lᵢ) choices. Each reserved location is a root of a known
nonzero polynomial of degree at most k, giving at most k^(a+b)
choices. Division recovers uᵢ. The sᵢ second-hit locations now have
at most k choices each by distinctness of the normalized polynomials.
Divide by Q^(a+b+sᵢ) for the unexposed draws at this step. Since
a+b ≤ lᵢ, multiplying these bounds proves (1).

### Choosing the last label

Use r = 4. Let H count active inside sites, J all recorded outside
sites and E the total number of outside hits on those sites minus J.
We would get exponent E in (1) without clipping the late counts.
Let I₃ count inside sites with exactly two zero differences, and O₃
outside sites with exactly three hits. Some order gives exponent at
least

    E − I₃/3 − O₃/4.                                         (2)

To see this, consider a prefix of p = 4 or 3 nonreference labels
and choose which label i goes last in it. The clipping loss is the
positive part of

    aᵢ − αᵢ − βᵢ + bᵢ − k.

Replace k by the average number of sites shared by i and another
nonreference label in this prefix, counting the specified inside
zeros and outside hits. This gives an upper bound by root counting.
Average the resulting expression **before** taking the positive
part, then choose a last label at or below the average.

For one site write c for the number of members among the p labels.
Inside, the contribution to aᵢ−αᵢ is one for a member if c ≥ 2.
Outside, bᵢ contributes one for a member if c ≥ 3. In either case
subtract c−1 divided by p−1 for each member with c ≥ 1, from the
shared-site bound. Inside also subtract one for the unique nonmember
when c = p−1, from βᵢ. Thus the average contribution inside for
c ≥ 2 is

    c(p−c)/(p(p−1)) − 1_{c=p−1}/p.

It is zero for p = 3 and positive only at c = 2 for p = 4, giving
1/3. Outside the positive contribution is possible only at p = 4,
c = 3, giving 1/4. All omitted terms are nonpositive. Choose the
fourth label, then the third on the remaining prefix. The first
two have no late hits. This proves (2). The order is determined by
the mask alone and costs no probability factor.

### Averaging the mask cost

Give the empty type weight one and each of the 14 active inside
and 11 outside types weight V/(5n). Normalize independently per
site and give g a uniform prior on 0 through k−1. Use binary logs
and write

    F = log(Q/k),     A = log(5n/V).

Sum the solvability indicators times their prior divided by the
bound (1) with exponent (2). The expectation is at most one.
Except with probability 2⁻³¹⁰ every realized mask satisfies

    F(E−I₃/3−O₃/4) − A(H+J) − 64 Σ dᵢ
        ≤ 310 + log k + 5000V/693.

Here n log(1+5V/n) ≤ 5000V/693. Replace exact inside zeros by
marked intersections in this inequality. Removing one membership
increases Σ dᵢ by one and changes H and I₃ by at most one each.
Since A+F/3 < 64 the left side can only decrease.

Average over five iid labels. Repetitions cost less than one bit
since even on repetitions the marked left side is at most 512m
and their probability is at most 10/N. The expected Σ dᵢ is
4(k−μ). For a site of frequency y put q = 1−y. In units of y²q
its expected contributions to E, I₃, O₃ and H+J are respectively

    6q²+8yq+3y²,    6yq,    4yq,    10q²+10yq+5y².

These identities follow by counting the two-, three- and four-hit
patterns, including the reference when counting total hits. Thus

    Σⱼ yⱼ²(1−yⱼ) h(yⱼ) ≤ 311 + log k + 5000V/693 + 256δ,
    h(y) = F(6−7y+4y²) − A(10−10y+5y²).

The [rational checker](radius_overlap.py) completes the square
once per layer. Even the minimum over the whole real line times
V exceeds the right side, proving v < V.

## 2. Outside pairs on L0 and L1

Select a uniform reference and t other labels without replacement.
Keep all marks of the others outside the reference's m marks.
Let Uₜ and Sₜ be the mean numbers of outside sites with at least
one and at least two hits. Conditional on the reference, deletion
still gives [the telescoping identity](RadiusHarmonic.md#1-count-pairs-by-deleting-one-label)
even with different outside counts.

Write w = m−k, L = 6, d = ⌈2n/w⌉, T = 10d. For iid sampling the
expected union per label at size L is

    Σ yⱼ(1−yⱼ) φ(yⱼ),    φ(y) = Σ_{i=0}^{L−1} (1−y)ⁱ / L.

The weights sum to m−μ ≥ w by the pair root bound including
diagonal correction (m−k+1)/N ≤ 1. Their weighted mean frequency
is v/(m−μ) ≤ V/w. Convexity and monotonicity of φ give

    U_L/L ≥ w φ(V/w) − 1.

The one-site allowance covers repeated labels by m binom(L+1,2)/N < 1.

### Encoding the intersections

Specify the reference mark set and a prototype subset of it.
Each other label describes its marked intersection by independently
flipping each prototype bit with probability p = (2V+1)/m < 1/2.
For the witness take the first other label's intersection as the
prototype. The mean number of flips per slot is at most 2V+1.
Indeed for iid reference, prototype and another label the mean is
2v. Conditioning on distinct labels increases the upper bound by
at most the factor N²/((N−1)(N−2)). The prototype slot uses no flips.
Hence the mean negative log cost per slot is at most m H₂(p),
where H₂(p) = −p log p − (1−p) log(1−p).

Condition on the reference locations. Subtract the reference and
impose the indicated roots in its marks. The mean remaining
dimension is t(k−μ+(m−μ)/(N−1)) ≤ t(δ+1). This includes the
correction for sampling different labels.

Apply [the outside pair test and normalization](RadiusHarmonic.md#3-charge-one-rank-increment-at-each-outside-pair)
with W = ⌊k/4⌋, G = log(Q/((k+W)d²)), P = log(Q/W). Use the
actual dimension for each description before averaging. Then

    G Sₜ ≤ C + t J + n log(1+binom(t,2)/d²),
    C = 310 + m (1+log(2.72 n/m)),    J = m H₂(p) + P(δ+1).

Summing as in RadiusHarmonic §4 contradicts the checked inequality

    G(w φ(V/w) − 1 − n/T)
      > C/L + J ln((2T−1)/(2L−1)) + 3n/(d ln 2).

## 3. Short polynomials with 129 more marks than coefficients

On L2 write n = 2,621,440 and T = 2¹⁷. The following are ordinary
list bounds for arbitrary tables and supports. The dimension is j,
the required mark count is w = 129+j and the cap is 2ᵇ. The last
two columns are parameters of the proof.

| j | w | b | L | a |
|---:|---:|---:|---:|---:|
| 5 | 134 | 17 | 8 | — |
| 6 | 135 | 25 | 16 | 8 |
| 7 | 136 | 35 | 128 | 10 |
| 8 | 137 | 46 | 256 | 11 |
| 9 | 138 | 58 | 1,024 | 12 |
| 10 | 139 | 71 | 2,048 | 13 |

In particular at dimension 101 and 230 marks, any fixed 96 sites
are marked together by fewer than 2¹⁷ labels. Subtract a member of
that group, divide differences by the 96 root factors and divide the
table differences off those roots as in [shortening](RadiusShorten.md).
This applies simultaneously to every choice of roots.

### Price pairs according to the sample size

Use the [outside pair test](RadiusHarmonic.md#3-charge-one-rank-increment-at-each-outside-pair)
without any inside sites. Let Uₜ and Sₜ be the mean numbers of sites
hit at least once and twice, respectively, in a uniform t-subset of
a fixed family of at least T labels. For 2ⁱ < t ≤ 2ⁱ⁺¹ set D = n·2ⁱ/8.
Give the empty choice weight one and each pair weight 1/D. The
normalizer per site is 1+binom(t,2)/D. Use W = 2. A nonzero
difference has at most j−1 roots, so the fresh test has factor
Q/(j+1) and costs 63 bits per rank increment. Subtract the first
label to leave at most j(t−1) increments. Since (j+1)n/8 ≤ 2²²,
each tested pair earns at least 42−i bits after paying for its choice.
Markov at 2³¹⁷ and averaging over samples give

    (42−i) Sₜ ≤ 317 + 63j(t−1) + n log₂(1+binom(t,2)/D).

The benefit of changing D is that a short sample pays less to name
a pair. The normalizer costs nearly the same on every doubling.
Divide by t(t−1) and sum over a doubling interval. The constant
telescopes, Σ 1/t ≤ ln 2 and the last sum is at most
n·2ⁱ/(2D ln 2) = 4/ln 2. By the
[deletion identity](RadiusHarmonic.md#1-count-pairs-by-deleting-one-label)
and U_T ≤ n this gives

    U_L/L ≤ 20 + Σ_{i=log₂ L}^{16}
        (317/2ⁱ⁺¹ + 63j·.694 + 4/.693)/(42−i).

### Induct on the dimension

Use w marks per label. If two uniform **distinct** labels have mean
intersection at most v then inclusion-exclusion through pairs gives

    U_L/L ≥ w − (L−1)v/2.

At j = 5 take v = 4 by root counting. The inequalities contradict
each other already at size T. At j > 5 suppose the family has more
than 2ᵇ labels. At each site the marking subfamily has size at most
2^(b−a) by removing that one root and using the preceding row. Thus
each frequency is at most 2^(−a). Sampling the second label without
replacement only decreases its chance of marking each of the first
label's sites. Take v = w/2ᵃ. In all six rows the lower bound exceeds
the upper by more than .06. The same good domain works at each step.
Neither the subfamily nor the chosen root needs an exception budget.

### Consequence for lists with lower overlap

Every R-site region contains at most h−1/2 marks per label on average
in a family of at least 2ᴮ labels at dimension 101 and 230 marks.
The table entries are R for each number h of shared roots.

| B | h = 96 | 95 | 94 | 93 | 92 | 91 |
|---:|---:|---:|---:|---:|---:|---:|
| 76 | 108 | 105 | 101 | 98 | 94 | 91 |
| 116 | 124 | 120 | 115 | 109 | 104 | 99 |
| 136 | 134 | 129 | 123 | 117 | 112 | 106 |
| 156 | 146 | 140 | 134 | 127 | 120 | 114 |

Indeed each h-subset identifies at most 2ᵇ labels by the row for
j = 101−h. Thus at most binom(R,h)2^(b−B) of the family as a
fraction can have at least h marks there. Multiplying by R−h+1 gives
at most 1/2. For example, 96 marks spread evenly over 124 sites
would contribute only 96²/124 < 75 to the mean intersection, yet
the first column at 116 bits rules out that entire concentration
pattern regardless of where the other marks fall.

## 4. One split for the mean intersection

Write λ = 33/4. We exclude any family of N ≥ 2¹⁰ labels with

    log₂ N + λ(μ−100) ≥ 22,     μ ≥ 91.5.

The optional transfer below replaces 91.5 by 83.5 at an additional
exception cost below 2⁻²⁶⁹. It gives the following cutoffs.

| List size at least | Mean intersection below |
|---:|---:|
| 2¹¹⁶ | 88.7 |
| 2¹³⁶ | 86.2 |
| 2¹⁵⁶ | 83.8 |

Among subfamilies of size s ≥ 2¹⁰ maximize z + λM, where z = log₂ s
and M is the subfamily's own mean intersection. Then M ≥ μ and
z ≥ 22 + λ(100−M). Distinct labels share at most 100 marks, so
M ≤ 100 + 130/s. Substituting s ≥ 2¹⁰ gives z > 20. Substituting
again gives z > 21.75.

If a site splits the maximizer with smaller fraction p ≥ .01, both
parts have at least 2¹⁰ labels. The weighted average of their mean
intersections exceeds M by p(1−p) times the squared distance between
their frequency vectors, at least p(1−p) from this coordinate alone.
The weighted log size loses the binary entropy H₂(p). This contradicts

    λ(1−p) > −log₂ p + 1/ln 2 ≥ H₂(p)/p.

The first inequality follows by concavity after moving log₂ p to
the left and checking .01 and 1/2.

Let h be the number of frequencies above .99, capped at 96. Retain
the labels marking the chosen h sites. By the union bound their
fraction is at least .04. At h = 96 this leaves more than 2¹⁷ labels,
contradicting §3. Otherwise M ≤ h+(230−h)/100 since every remaining
frequency is below .01. Thus h ≥ 91, or h ≥ 83 with the transfer.
The retained log size exceeds

    F(h) = 22 + λ(100−h−(230−h)/100) − 5.

For 91 ≤ h ≤ 95 this exceeds the cap exponent from §3. It suffices
to check F(95) > 35, F(93) > 58 and F(91) > 71 by monotonicity.

### Optional transfer for h below 91

On 19 blocks of 2¹⁷ sites the last row of the
[jet proof](notes/RadiusJetGlobal.md#proof-of-the-theorem) applies
the ordinary prefix argument directly at dimension 13 with 132 marks,
cap 2⁷² and 214 trials, before coefficient splitting. On 20 blocks
use dimension 13, 142 marks and cap 2⁷³. A uniform 19-block-size
subset of indices retains at least 132 of any 142 marks with probability

    p = Σ_{i=132}^{142} binom(19·2¹⁷,i) binom(2¹⁷,142−i)
        / binom(20·2¹⁷,142) > 7/8.

The [first-moment transfer](RadiusTransfer.md#transfer-lemma) therefore
costs less than 8 times the source exception since 1/(p−1/2) < 8.

At h ≥ 88 remove just 88 common roots. Otherwise choose d = 88−h
additional roots by incidence counting. This keeps at least

    binom(230−h,d) / binom(n−h,d) ≥ (143/n)^d ≥ 2^(−57d/4)

of the retained labels. In both cases the dimension becomes 13
with 142 remaining marks. But F(h) > 73 + (57/4) max(0,88−h)
throughout [83,90] by checking the two endpoints and concavity of
the difference. This excludes the remaining cases. The unrestricted
dimension-101 bound is still open.

## Reproduction

Run `python radius_overlap.py` with assertions enabled. The L0 and
L1 tests cost 77,830 units of 2⁻³¹⁰. The six short-list bounds cost
782,952 units of 2⁻³¹⁷. Their sum is below 2⁻²⁹³. The checker uses
rational inequalities per doubling interval. For the optional
transfer also run `python radius_jet_global.py` for the dimension-13
source row. The additional 8 · 214 units of 2⁻²⁸⁰ cover the transfer.
