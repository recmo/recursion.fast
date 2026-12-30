# A list bound independent of mark frequencies

Use the random sites, distinctness assumption and table model of
[RadiusHarmonic](RadiusHarmonic.md). The following bounds hold
simultaneously except with probability below 2⁻²⁹⁰. All choices of
labels, table and marks can follow the draws.

| Layer | n | k | m | j₀ | w₀ = m−k+j₀ | u | cap |
|---|---:|---:|---:|---:|---:|---:|---:|
| L0 | 13,369,344 | 24,838 | 45,000 | 2,800 | 22,962 | 7 | 2⁷⁷ |
| L1 | 5,242,880 | 1,556 | 3,180 | 180 | 1,804 | 27/5 | 2⁷⁷ |
| L2 | 2,621,440 | 101 | 230 | 11 | 140 | 4 | 2⁷⁶ |

**Short polynomials.** At most the stated cap of distinct polynomial
tuples of degree below j₀ can each mark w₀ agreements. There is no
restriction on where these marks lie.

**Original degree.** The same cap holds at degree below k and m marks
under any one of these hypotheses.

* The labels share at least k−j₀ agreements.
* They have the form F + A gᵢ with fixed rational tuples F,A and
  scalar polynomials gᵢ of degree below j₀.
* Their differences span at most one dimension over E(X^q) in
  characteristic two. Here q = 4 on L0 and L1, q = 8 on L2 and
  E is an algebraically closed extension.

The [rational coordinate extension](RadiusField.md#4-smaller-indices-by-interpolation)
allows changes of variable chosen after observing the draws.
The proposed 13/10/8 schedule needs these bounds on list
size for arbitrary labels. That step remains open.

## 1. Reduce to two degree ranges

Write j for a degree bound and w for a required number of marks. We
prove the cap in each row below. Use exactly w marks by discarding extras.

| Range [l,h] for j | w |
|---|---|
| [j₀,j₀] | w₀ |
| [⌊j₀/q⌋+1,⌈k/q⌉] | max(w₀, m−k+qj−q+1) |

To see the implications, count the a sites in the marked union at
which every label agrees with the table. If a ≥ k−j₀, subtract one
label from the table and all labels, then divide by the product of
k−j₀ common root factors. Discard those sites. The remaining marks
give the first row.

Otherwise discard all a common sites, leaving at least w₀ marks per
label. By the [shared-site determinant](RadiusSpan.md#2-a-determinant-for-a-shared-site),
any two labels marking the same remaining site have equal projected
scalar values there. In the single-generator case these are gᵢ, giving
the first row. In the E(X^q) case divide the differences by the a
common factors and group powers modulo q as in RadiusSpan §1.
Projection to one independent coordinate preserves distinctness and
gives degree below j = ⌈(k−a)/q⌉. Since k−a > j₀ and k−a ≥ qj−q+1, the second row
applies. In both cases the projected table can be defined site by
site. With just one label the cap is immediate.

## 2. Choose a prefix by maximizing a ratio

Set R = u/(u−1), b = Rj < w. Use these constants throughout.

| Layer | C | T | z₀ |
|---|---:|---:|---:|
| L0 | 2,400 | 5,300 | 5 |
| L1 | 20,000 | 29,500 | 7 |
| L2 | 90,000 | 190,000 | 8 |

Suppose a finite list exceeds the cap, which is at least T(n/w₀)ᵘ.
For each nonempty sublist let B be the minimum total site weight
needed for b weighted marks per label on average, with site weights
in [0,1]. Order sites by decreasing mark frequency. Moving weight
to earlier sites gives a minimizing prefix, possibly with a fractional
last site. Uniform weights b/w show b ≤ B ≤ nb/w.

Choose a sublist maximizing N/Bᵘ where N is its size. Comparison
with the full list gives N ≥ T xᵘ where x = B/b and 1 ≤ x ≤ n/w₀.
Every label has at least j marks in the first ⌊B⌋ sites P. Indeed,
remove one label, leaving proportion r = (N−1)/N and mean weighted
count v in the original prefix. If v ≥ b, scaling its weights by b/v
and using maximality gives r vᵘ ≤ bᵘ. This also holds if v < b. Hence

    rv ≤ b r^(1−1/u) ≤ b(1−(1−1/u)(1−r)).

The last inequality is the tangent at one. The removed label thus
contributes at least b(1−1/u) = j weighted marks. Dropping the
fractional site loses less than one mark. Outside P every frequency
y is at most b/B = 1/x, and their sum is at least w−b.

## 3. Count only the prefix entries used by a sample

Fix j marks per label in P. For a uniform t-subset of the N labels
write Uₜ and Sₜ for the mean numbers of outside sites hit at least
once and twice. Let Dₜ be B minus the mean size of the union of
the chosen inside marks. Use binary logs and put

    W = max(2,⌊h/4⌋),   p = log(Q/W),   Q = 2⁶⁴,
    G(t) = G₀ − log t,   G₀ ≤ log(2Q/((h+W)C)).

Use the directed lower bound G₀ in the checker, giving G(T) > 25.
The [pair test](RadiusHarmonic.md#3-charge-one-rank-increment-at-each-outside-pair)
gives simultaneously for 2 ≤ t ≤ T

    G(t) Sₜ ≤ K + tA − p Dₜ,
    K = 330 + log n + B log(2.72 n/B) + p(B−j),
    A = j log(2.72 B/j) + n/(C ln 2).

Choose the integer prefix size uniformly from 1 through n, its
sites uniformly and j inside marks uniformly per label. After
subtracting the first label, interpolate using only the table entries
in the chosen union, with the first j entries fixed to zero. This
gives mean parameter count B−Dₜ−j. Bound the binomial costs by
binom(s,r) ≤ (2.72s/r)ʳ and round the prefix size up to B in those
bounds by monotonicity. Outside give each pair weight 2/(Ct) and
the empty mask weight one. The normalizer is at most 1+t/C.
Markov costs 2⁻³³⁰ per layer, range, j and t, with fewer than
6·8192·2¹⁸ trials.

## 4. Sum the pair bounds

Write g = 5/4, s = gx and c = 11/5. For integer L equal to either
rounding of s we have 1 ≤ L ≤ T/2. By [deletion](RadiusHarmonic.md#1-count-pairs-by-deleting-one-label),

    U_L − Ln/T ≤ L Σ_{t=L+1}^T Sₜ/(t(t−1)).

Split K+tA into K+A and (t−1)A. The sum of 1/(tG(t)) is at most
its integral from L to T, namely (ln 2) ln(G(L)/G(T)), since the
integrand decreases. For the constant term use

    1/(t(t−1)G(t)) ≤ 1/((t−1)(G(t−1)−c)) − 1/(t(G(t)−c)).

After clearing denominators this requires
(t−c/G(t)) log(t/(t−1)) ≤ c(1−c/G(t)). The left is at most two
by monotonicity of t log(t/(t−1)) for t ≥ 2. The right exceeds two.

Average the inequalities over the two roundings L with mean s.
Both 1/(G(L)−c) and L ln(G(L)/G(T)) are concave by differentiation.
The interpolated probability of missing a site of frequency y is at
most (1−y)^⌊s⌋ (1−(s−⌊s⌋)y) ≤ exp(−sy). The chord on [0,1/x]
therefore gives E U_L ≥ x(1−exp(−g))(w−b).

**Unused entries.** Keep the Dₜ saving only for L < t ≤ 2L.
Given L, take t with masses 2L/(t(t−1)) on this interval. These
sum to one and E[t | L] ≤ 2L ln 2 by integration. For t iid
labels Jensen gives at least B(1−j/B)ᵗ unused entries in expectation.
Include weight B−⌊B⌋ at frequency zero. Replacing repeats to obtain
a uniform distinct sample costs at most j binom(t,2)/N ≤ 11j/T
entries on average, since t ≤ 2(gx+1) and N ≥ Tx².

Put v = j/B. Since v E t ≤ 2g ln(2)/R ≤ 3/2, Jensen in t gives

    E Dₜ ≥ B(1−v)^(3/(2v)) − 11j/T ≥ .22(B−1.5j) − 11j/T.

Indeed (1−v)^((1−v)/v) ≥ exp(−1) by integrating 1/(1−v).
Use (1−v)^(3/2) ≥ 1−1.5v and exp(−3/2) > .22.
All these t exceed s. Thus the mean saving before division by s
is at least p E Dₜ/(2G(s)), which is at least
p(.10B−.20j)/(G(s)−c) since G(s) > 25 and T ≥ 5,000.
For a negative lower bound the assertion is automatic.

Combining the displays and dividing by s gives

    (w−b)(1−exp(−g))/g − n/T
      ≤ (K + A − p(.10B−.20j))/(s(G(s)−c))
        + A (ln 2) ln(G(s)/G(T)).                              (1)

## 5. One quadratic per endpoint

Write z = log x, Y = log(n/w₀), a = G(g), F = G(T) and define

    A₀ = j log(2.72 R) + n/(C ln 2),
    E = max(0, 330 + log n + A₀ + jY − .8pj),
    M = j(.9p + log(2.72 n/(Rh))) + (h−j)/ln 2.

Then A = A₀+jz. Use j log(h/j) ≤ (h−j)/ln 2 and x ≥ 1 to bound
the first term on the right of (1) by

    E/(g(F−c)) + (R/g)(M−jz)/(a−c−z).

Replace the fraction containing z by its chord on [0,Y]. It is
convex since M ≥ j(a−c). In the second term of (1) replace
ln((a−z)/F) by its tangent at z₀. The upper bound is now a concave
quadratic in z. Complete the square on z ≥ 0, replacing a negative
linear coefficient by zero.

In the second range lower bound w by m−k+qj−q+1. For fixed z the
upper bound is convex in j since E is a maximum of affine functions
and all other terms are affine. Checking the endpoints suffices.
The [rational checker](radius_width.py) certifies these lower bounds
on the gap in (1), in thousandths of a mark.

| Layer | j₀ | Second range left | Second range right |
|---|---:|---:|---:|
| L0 | 359,380 | 6,575,210 | 1,709,139 |
| L1 | 60,022 | 549,475 | 2,480 |
| L2 | 3,152 | 32,405 | 42,742 |

All gaps are positive, contradicting (1).

## Formalization plan

Prove the prefix lemma on a finite incidence matrix. Keep the
probabilistic pair test separate, parameterized by a finite prior and
the size of the interpolation union. Prove deletion, sampling without
replacement and the two rounding identities for arbitrary incidence
sets. The final analytic step needs one telescoping inequality,
concavity and a quadratic bound. For directed rounding enlarge Y,
decrease F, decrease a in the fraction and increase a inside the
logarithm before taking its tangent. The checker uses directed binary
logs, .693 < ln 2 < .694 and Taylor bounds for the two exponential
constants. These calculations are outside Lean.
