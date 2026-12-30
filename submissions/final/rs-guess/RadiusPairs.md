# A list bound from the overlap of two labels

Keep the [two-derivative setup](RadiusColors.md#statement), including
distinct locations on the marks, the adjustments of degree below d,
and the unclassified fraction ε. Draw two labels independently and
uniformly from the list, allowing equality. Let I count their common
marks, ignoring colors. Define

    p = m/n,   μ₀ = m²/n,   V₀ = m²(m−1)²/[n(n−1)],
    ξ = E[I(I−1)]/V₀ − 1.

Uniform independent m-subsets give ξ = 0. No independence of colors
across sites is required. With joint failure probability below 2⁻³⁰⁰
over the random locations, each test implies its list cap.

| Layer | m | Cap | Sufficient test | t | j | cut H | λ |
|---|---:|---:|---|---:|---:|---:|---:|
| L0 | 45,000 | 2⁷⁷ | 55ξ + 52ε + .004d ≤ .41 | 920 | 326 | 167 | 81 |
| L1 | 3,180 | 2⁷⁷ | 37ξ + 52ε + .055d ≤ 1.17 | 5,110 | 1,814 | 3 | 75 |
| L2 | 230 | 2⁷⁶ | 36ξ + 52ε ≤ .54 | 35,332 | 12,538 | 1 | 71 |
| L2 | 230 | 2¹¹⁶ | 36ξ + 52ε ≤ 1.02 | 35,332 | 12,538 | 1 | 71 |
| L2 | 230 | 2¹⁵⁶ | 36ξ + 52ε ≤ 1.50 | 35,332 | 12,538 | 1 | 71 |

On L2 require d = 0. Each [extra initial BEEP sample](RadiusBEEP.md)
buys 40 bits. At ε = 0 the admissible ξ rises from .015 to .02833
with one sample and .04166 with two. Both the moment
test and derivative classification remain hypotheses for general lists.

Use the [record and log mass Z](RadiusColors.md#sampling-and-interpolation)
unchanged with the even t,j above and identity credit b equal to the
cap exponent on L2, zero elsewhere. We replace the averaging argument.
All scores below are per site, so the target is a positive mean of Z/n.

## One moment controls both losses

Write xₐ and xₐᵦ for mark and joint mark probabilities. Put
μ = E I = Σ xₐ² and ψ = μ/μ₀ − 1 = meanₐ (xₐ/p−1)².
On ordered distinct pairs center xₐᵦ by subtracting m(m−1)/[n(n−1)].
The squared norm of this array is V₀ξ by independence of the two labels.
Its row sums are (m−1)(xₐ−p), the same as those of

    Bₐᵦ = (m−1)(xₐ+xᵦ−2p)/(n−2).

The residual is orthogonal to B by its zero row and column sums. Hence

    V₀ξ ≥ Σ Bₐᵦ² = 2(m−1)² Σ (xₐ−p)²/(n−2),
    ψ ≤ ξ(n−2)/[2(n−1)] ≤ ξ/2.

### Variance before clipping

Fix the current label and reveal its i predecessor labels one by one.
For any of the three counts L+V, L+V+2Hₑ, V (Hₑ counts eligible
second hits), a mark contributes a variable of range length at most
w = 2, 2, 1 respectively. At each reveal let Dₐ be the change in its
conditional mean from a hypothetical miss at a to the observed symbol,
averaging over future rows. The centered change is the increment in
conditional expectation. Dₐ vanishes on a miss or after two previous
hits, and |Dₐ| ≤ w.

Conditional on history, the squared mean of Dₐ is at most xₐ E Dₐ².
The centered increments are orthogonal and their variances sum to
at most w²/4. Also at most two Dₐ are nonzero on any path. Summing
over reveals and averaging over histories gives

    (1−xₐ) Σ E Dₐ² ≤ w²/4,    Σ E Dₐ² ≤ 2w²,
    Σ E Dₐ² ≤ (1+8xₐ)w²/4.

For the whole count sum over marks of the current label. At one reveal
at most I terms can change, where I is its overlap with that row.
The conditional variance of the increment is at most

    E (Σ Dₐ)² ≤ E [I Σ Dₐ²] ≤ H Σ E Dₐ² + w² E[I(I−H)₊].

Sum over reveals, divide by m² and average over current labels and
i = 0,…,t−1. The variance of the count fraction conditional on the
current label and i thus averages at most w² R/4, where

    R = H/m (1+8μ/m) + 2(t−1)/m² E[I(I−H)₊].

For H = 1 the last expectation is V₀(1+ξ). Otherwise H > μ₀ > 1/2.
Bound it above by

    H² [V₀(1+ξ)+μ₀−μ₀²] / [4μ₀(H−μ₀)].

Indeed for I ≥ H the difference H²(I−μ₀)² − 4μ₀(H−μ₀)I(I−H)
is ((H−2μ₀)I+Hμ₀)². Take expectations using μ ≥ μ₀.
Use μ ≤ μ₀(1+ξ/2) in the first term of R. Denote the resulting
affine upper bound by R̂(ξ).

The [clipping inequality](RadiusColors.md#correlation-penalty) uses
the same coefficients at every slot, so the average suffices. With
W = U−2O−β, g = .10 on L0,L1 and .13 on L2 the penalty is at most

    C R̂(ξ),    C = pt [4(P+O)+2W]/(16g).

## Frequency loss by thinning

At a site write x = pz for its frequency. For a mark with conditional
color proportion c (zero when unclassified), put v = c(2−c). Use
fᵢ(x), gᵢ(x) for probabilities of at least two and exactly one hit
in i trials. Define clip(q,g,u) as the average of min(q±g,u).
With h = ⌊k/2⌋ set

    Aᵢ = clip(k/m,g,(1+v)fᵢ),
    Bᵢ = clip(k/m,g,(1+v)fᵢ+2c gᵢ),
    Mᵢ = clip(h/m,g/2,v fᵢ),
    D = P−F/2,    Gᵢ = (P+O)Aᵢ + W Mᵢ + βv fᵢ.

After charging variance, the site contributes the conditional
color average of

    L_c(x) = x [Σ_{i<t} Gᵢ(x) + D Σ_{i<j} (Bᵢ−Aᵢ)(x)].

In the first j terms the net coefficient of Aᵢ is F/2+O > 0.
Thus L_c is concave in c and L_c(x)/x increases weakly in x.
Indeed all three inputs increase weakly with the number of hits
since 1+v ≥ 2c.

Set y = 2p and first take 0 ≤ x ≤ y. Tick independently in each
slot with probability x/y, and let Nᵢ count ticks strictly before
slot i, starting at zero. Running Bernoulli(y) trials only at ticks
gives Bernoulli(x) hits. By concavity of clipping, each term at x
dominates its expected counterpart at y with Nᵢ predecessors. Apply
this to the positive coefficients before separating the early terms.
The current tick is independent of Nᵢ, so multiplication by x equals
multiplication by y and restriction to tick slots in expectation.
Writing S_X(r) = Σ_{i<r} Xᵢ(y) gives

    L_c(x) ≥ y E [S_G(Nₜ) + D (S_B(Nⱼ)−S_A(Nⱼ))].

Put T = t/2 and J = j/2. All prefix sums are convex in the integer
index. Support S_G and S_B from below at T,J by slopes G_T,B_J.
For the subtracted term use 0 ≤ Aᵢ₊₁−Aᵢ ≤ 2y by coupling one trial.
Summing the arithmetic progression in either direction gives

    S_A(J+s) ≤ S_A(J) + s(A_J+A_{J−1})/2 + y s².

Since E Nᵢ = iz/2 and Var Nᵢ ≤ i/4 we obtain

    L_c(x) ≥ L* + d_c(z−1) − D y² j/4 − D(pj)²(z−1)²,
    L* = y [S_G(T)+D(S_B(J)−S_A(J))],
    d_c = p [t G_T + jD(B_J−(A_J+A_{J−1})/2)].

### Terms outside the slot sum

Use the [second-hit time bound](RadiusCoverage.md#time-of-the-second-hit)
of .39t per site. The pair and early flag terms use fₜ(x) and fⱼ(x).
Put a₁ = a−e+b/(m−k+1) > 0. At x = p take the lower bound

    base₀ = e + a₁ fₜ(p) + .39t l − fⱼ(p) − Pk(t−1)/n
            + b[t/n−1/(m−k+1)] − Dj/n.

Use the same directed constant throughout, rounding fₜ down and fⱼ up.
The extra d costs P(t−1)d/n. The second derivative of fᵢ is
i(i−1)(1−x)^(i−3)(1−(i−1)x), at most i². For i = t its minimum
at 2/(t−1) is at least −.14t² by the first six terms of the binomial
expansion of (1+2/(t−3))^(t−3). Taylor's inequality at p cancels
the linear term on averaging since mean z = 1. This costs at most

    [.07 a₁(pt)² + (pj)²/2] ψ.

## A finite inequality for every color proportion

Set base = base₀−D y² j/4. For each c = i/10 take the pair
Rᵢ = (base+L*, d_c). For two classified colors interpolate each
L_c(x) from below by concavity between neighboring tenths, then
weight by c and 1−c. Write

    X(i,r) = [i Rᵣ + (10−i) R_{10−r}]/10.

On interval i to i+1 in tenths the three coefficients of the
resulting quadratic in the basis (1−u)², 2u(1−u), u² are
X(i,i), [X(i,i+1)+X(i+1,i)]/2 and X(i+1,i+1). Here u = 10c−i.
Symmetry reduces this to i = 0,…,4. For every coefficient (a',d')
use q = 0, and separately for R₀ use q = 26. Take A to be a
common lower bound on

    a' + q − (d'+q−λ)²/48.

Completing the square and using the nonnegative basis gives, with
K = 12+D(pj)², the following bound for base₀ plus the color average
of L_c(x) in the binary case or the unclassified case respectively,

    A + λ(z−1) − K(z−1)² − qz.

This extends past z = 2. The slot sum there grows at least linearly
from the origin by monotonicity of L_c(x)/x. The resulting line
including base₀ has slope (A+λ−K−base₀)/2−q, at least the derivative
of the displayed parabola at 2 since A−base₀+3K ≥ λ.

For a fraction u of unclassified hits, rescale the other proportions
to sum to one. Concavity gives weight (1−u)² on the binary bound
and the rest on the unclassified bound, including u = 1 directly.
The loss is at most 52uz, averaging to 52ε.

## Certificate

Run [radius_pairs.py](radius_pairs.py) with assertions enabled.
It uses the [directed geometric sums](RadiusColors.md#verification-and-exception-probability)
and takes the worse endpoint for each enclosed slope. Define

    cost(ξ) = C R̂(ξ) + [K + .07 a₁(pt)² + (pj)²/2] ξ/2.

| Layer | A above | cost(0) below | cost slope below |
|---|---:|---:|---:|
| L0 | 1.8813 | 1.4612 | 55 |
| L1 | 2.3142 | 1.1313 | 37 |
| L2, 76 bits | 2.0106 | 1.4642 | 36 |
| L2, 116 bits | 2.4929 | 1.4642 | 36 |
| L2, 156 bits | 2.9752 | 1.4642 | 36 |

Thus E Z/n ≥ A−cost(ξ)−52ε−P(t−1)d/n > .001 under each test.
Even with repetitions the slot credit is at most PB+βV since
M ≤ A/2 and W ≤ −2O. The PB terms cancel against the rank debit
as Σ B ≤ (t−1)k. Hence Z/n ≤ F+βtm/n+bt/n < 64+8+3 < 256. Removing
repeated samples and samples with Z/n ≤ 1/2000 leaves probability
above 2⁻²⁰ for any list exceeding the cap. The allocated mass then
exceeds 2^(n/2000−20) > 2³¹⁰. Its expectation is at most one for
each fixed row and d, and there are only 103+22+1+1+1 choices.

## What a counterexample must concentrate on

There is a stronger interpretation when all marks are classified.
Fix any row with cap N and a permitted d. Write ξ₀ for the largest
excess allowed at ε = 0. If a list exceeds N, there is **one** array
of nonnegative weights wₐᵦ on ordered distinct sites, summing to
m(m−1), such that all but at most N labels satisfy

    Σ_{a≠b both marked by the label} wₐᵦ > V₀(1+ξ₀).

The same weights work for the whole list. For comparison a uniform
m-subset has expected sum V₀. This gives a concrete remaining case
even when the original list has highly uneven frequencies.

To prove this, the argument above works for any iid law on labels
with each atom at most 1/(N+1). The repeat bound follows by conditioning
on the first label of each pair. For L2, allocate to a sample the
product of the probabilities of its undetermined slots. These slots
are visible from the record. Their labels determine the entire sample
by reconstruction in order, so the allocations sum to at most one.
Each determined slot earns at least log₂ N bits relative to the iid
law. Thus the same mass event covers all choices of law simultaneously.

For a label f let v_f indicate its ordered pairs of marks. Take w of
minimum squared norm in the convex hull of averages of v_f over
N+1 distinct labels. Every such convex combination comes from an
allowed law. Consequently ‖w‖² > V₀(1+ξ₀) by the moment test.
For any other point v of the hull, expanding the squared norm on
the segment from w to v gives ⟨w,v⟩ ≥ ‖w‖². If N+1 labels failed
the displayed inequality, their average would contradict this.
