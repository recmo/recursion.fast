# Predicting a label from sampled marks

Use the model of [RadiusCut](RadiusCut.md) for the first two layers.
Draw evaluation points independently and uniformly from a set of
2⁶⁴ distinct field elements. Every label is a
distinct polynomial tuple of degree below k with m chosen matches to
the same table, with distinct locations on the marked support.
Labels, table and marks can be chosen after the draws. We retain
the 2⁷⁷ list cap on each layer.

| Layer | n | k | Old m | New m | ρ | u | ε | λ | β |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| L0 | 15,204,352 | 24,838 | 93,500 | 90,500 | 1.143 | 8 | .0491 | .1431 | 1.167 |
| L1 | 3,801,088 | 1,556 | 6,750 | 6,550 | 1.200 | 6 | .0670 | .2001 | 1.035 |

On both layers (1−1/u)ρ ≥ 1, so the prefix guarantee of
[RadiusBasis](RadiusBasis.md) gives k marks for each retained
label even after rounding down.

The improvement comes from a second way to use the degree bound.
Several marks of a random label give information about the rest of
its marks. If pairs of sites often occur together, averaging the
predictions from the individual marks is accurate. But two distinct
labels consistent with the observations still share fewer than k
marks. The prefix width limits how much the predictions from two
marks can reinforce one another.

## Setup

As in [RadiusBasis](RadiusBasis.md), start with a finite offending
list and choose a sublist maximizing size divided by the u-th power
of the least fractional width w covering b = ρk marks on average.
Let M ≥ N be its size, a = k/m, A = b/m. Write x = w/b. If x ≥ left
then M ≥ 2⁷⁷(left · m/n)ᵘ. Any subcollection of fraction r has
minimum width at least w r^(1/u), by maximality. Thus a fractional
region of that width or smaller covers at most b marks on average
there. Otherwise scaling down would contradict minimum width.

Use normalized inner product ⟨v,z⟩ = Σ_h v_h z_h / m.
Identify a label U with its vector of mark indicators, of unit norm.
Write y_j = Pr(j ∈ U), q_jh = Pr(j,h ∈ U) for a uniform label of
the sublist. Ignore sites of zero frequency. Let X_j = E[U | j ∈ U],
so X_j(h) = q_jh/y_j. Write E_* for the site law y_j/m.

## A bound for the mean predictor

Fix a positive frequency τ. For any weights

    0 ≤ g_j ≤ min(1,y_j/τ),      l_h = min(1,τ/y_h),

use the predictor F_j(h) = g_j l_h X_j(h). Given U, let J be a
uniform mark of U. Put Z_U = E[F_J | U]. For a fresh uniform label V,

    R_U(V) = Σ_{j ∈ U ∩ V} g_j / (m y_j),
    Z_U(h) = l_h E_V[R_U(V) V_h].

Remove V = U from R by setting its weight to zero, denoting the
new predictor by Z'. The discarded contribution has norm at most
1/(Nτ), since R ≤ 1/τ. Both predictors have norm at most one by
convexity. Denote the mean of the remaining weights by G. Then
G ≤ E[g_J | U] ≤ 1. Each remaining weight is at most a/τ by
the degree bound. In particular Z'(h) ≤ l_h y_h a/τ ≤ a and
Σ_h Z'(h) ≤ mG.

Choose P ≥ a with (P · left · A)ᵘ · .999τ ≥ a and require
Nτ ≥ 10¹⁰. Consider the fractional region Z'/P.
If G ≥ 10⁻⁷, put s = floor(MGτ/a), so s/M ≥ .999Gτ/a.
After normalization each remaining label has weight at most 1/s.
The mean of any statistic under these weights is bounded by the
average of its largest s values, by filling the largest first.
The region has width at most

    mG/P ≤ w (.999Gτ/a)^(1/u) ≤ w (s/M)^(1/u).

Thus its normalized average mark count under these weights is at
most A. Since l_h ≤ 1, this gives

    ‖Z'‖² ≤ E_V[R'_U(V) ⟨Z',V⟩] ≤ P A G.

If G < 10⁻⁷, the simpler bound ‖Z'‖ ≤ G suffices. Restoring the
discarded contribution costs at most 2/(Nτ) in squared norm. Hence

    E ‖Z_U‖² ≤ P A E_* g + 10⁻⁶.                            (1)

## Several observations of the same label

Draw d marks J₁,…,J_d independently with replacement from U, and
let Y be their average predictor. Write H = E ⟨U,F_J⟩. The
conditional mean of U given J=j is X_j, so E ‖F_J‖² ≤ H. The
off-diagonal terms of E ‖Y‖² use (1) by conditional independence.

Given the ordered observations, the posterior on labels is uniform
over the labels containing them. Its mean vector B has squared norm
equal to the conditional expected overlap of two independent
posterior labels. Distinct labels have overlap at most a. For
each possible ordered observation with s compatible labels, the
observation probability s/(M m^d) times posterior repeat probability
1/s is 1/(M m^d). There are at most n^d ordered observations.
Therefore E ‖B‖² ≤ a + (n/m)^d/N. Cauchy–Schwarz gives

    H² = (E ⟨B,Y⟩)²
       ≤ (a + (n/m)^d/N) [H/d + (1−1/d)(P A E_* g + 10⁻⁶)].

Let X = 1 + (n/m)^d/(Na). Applying z² ≥ 2hz−h² at z = H/a
with 2h > X/d yields

    H/a ≤ b₀ + b₁ E_* g,
    b₀ = (h² + X(1−1/d)10⁻⁶/a)/(2h−X/d),
    b₁ = X(1−1/d) P A / (a(2h−X/d)).                     (2)

## Applying the prediction bound to the covariance

Define the quadratic form

    Q(v) = Σ_{j,h} q_jh² v_j v_h / (m² √(y_j y_h)).

It is positive semidefinite. The matrix q_jh² is the Gram matrix
of products of mark indicators on two independent labels, and
the other factors rescale coordinates. Put f_j = √(g_j l_j).
The arithmetic-geometric mean inequality applied to the two
orientations of each pair gives

    Q(f) ≤ Σ_{j,h} q_jh² g_j l_h / (m² y_j) = H.

For an arbitrary signed vector z, the row estimate in
[RadiusTrim](RadiusTrim.md) gives

    Q(z) ≤ a E_* z² + Σ_j z_j² / (mN).                       (3)

Indeed apply 2uv ≤ u²+v² with u = z_j/√y_j and v = z_h/√y_h.
For two independent uniform labels, Σ_h q_jh² is their expected
intersection size times the indicator that both contain j, averaged
jointly. This is at most k y_j² + m y_j/N by the degree bound
and the chance of repeating the same label.

Fix a trimmed trial of length t and let d_i be the positive tangent
for i predecessors, for i from 1 through t−1. For a mark at
frequency y let v_i(y) = Pr[Bin(i,y) ≥ 2]. Put

    W(y) = Σ_i v_i(y)(1−v_i(y)) / (t d_i).

Here W denotes the variance weight, separate from the degree
parameter in the probability estimate. Let L_i count late hits as
in RadiusCut. The covariance estimate of RadiusTrim, before using
the row bound, and then Cauchy–Schwarz in i, give

    Σ_i E Var(L_i/m | U) / (t d_i) ≤ Q(√W).

To see this, for sites j,h in U use the conditional covariance bound
q_jh times the geometric mean of v_i(1−v_i)/y at the two sites.
Averaging membership contributes the other factor q_jh. The weighted
sum in i of the geometric means is bounded by the geometric mean of
the corresponding weighted sums.

For 0 < r < 1 and c > 0 split √W into cf and √W−cf. The quadratic
form bound Q(u+v) ≤ Q(u)/r + Q(v)/(1−r) follows by expanding a
square. Apply (2) to f and (3) to the residual. Since d_i ≥ 1/8
and c ≤ 2 in the trials using this bound, W ≤ 2 and the residual
has squared coordinates at most 4. We get

    Q(√W)/a ≤ E_* [c²(b₀+b₁ f²/l)/r + (√W−cf)²/(1−r)]
                + 4n/(kN(1−r)).

Here l = min(1,τ/y) is the site weight. This works for **every**
choice 0 ≤ f ≤ √(l min(1,y/τ)), taking g = f²/l. No regularity of
the frequency profile is assumed. The checker subtracts the right
side from E_* W and multiplies by kt/4 to improve the bound for
the sum of clipped counts in RadiusCut. It leaves the original
diagonal allowance in place, which only lowers the result. The
correction applies after summing over i. No individual variance
bound with this saving is needed.

## Directed arithmetic

The files `radius_predict.json` and `radius_predict1.json` each contain m, 1000β and the
regions [left, cap, N, bands] in order of increasing x. A zero cap
means no upper limit. Use the width adjustment E_*[prefix/y] ≤ A cap
on bounded regions. The prefix and interpolation rows of RadiusCut
are unchanged, extending the pair bonus through 45 hits. Trimmed
rows append [c,r,h,d] in units of 10⁻⁸. L1 encodes repeated
tangents d_i as [count, value] pairs summing to t−1 positions. Four zeroes retain the
previous variance bound. Use the lower endpoint of the cutoff
band for τ when the correction is active.

The function `prediction` rounds P upward and verifies its width
inequality by integer powers. It bounds W on each frequency interval
by enclosing every binomial probability and taking extrema of
v(1−v) on its enclosure. It lowers l to its minimum on the interval
and restricts f using this lower l and the lowest frequency. These
changes can only increase the optimized cost. It remains to lower
bound the minimum over the W interval of

    W − min_f [c²(b₀+b₁ f²/l)/r + (√W−cf)²/(1−r)].

The unconstrained minimizing f is proportional to √W. Up to the
point where it reaches its cap the displayed expression is affine
in W. Beyond that point it is affine plus a nonnegative multiple
of √W, with matching derivative at the transition. It is concave,
so only endpoints are needed. At each endpoint any feasible f
suffices for a lower bound. The checker rounds both coefficients
of the cost upward, chooses an integer-scaled feasible f and adds
one unit of square root error before squaring the absolute residual.

For the pair bonus the checker starts with an upper bound on the
probability of exactly two hits, retaining 512 extra binary places.
It then multiplies by (t−j)y/((j+1)(1−y)) to move from j to j+1
hits, rounding upward before subtracting each probability from
the lower tail estimate. For y = 1 every subtracted mass is zero,
since the recurrence only visits j < t. Keeping the extra places
matters when the mode is far above two.

## Reproduction

Run in this directory with Python assertions enabled.

    python radius_blend.py 0 --predict
    python radius_blend.py 1 --predict
    python radius_blend.py 2 --cut
    python radius_holdout.py --predict
    python radius_tail.py

| Layer | x range | N | Bands | Trials |
|---|---|---:|---:|---:|
| L0 | [1,2] | 238,096 | 22 | 52 |
| L0 | [2,12] | 60,952,978 | 32 | 107 |
| L0 | [12,18] | 102,377,599,929,949 | 48 | 175 |
| L0 | [18,n/m] | 2,623,825,910,704,692 | 102 | 429 |
| L1 | [1,2] | 3,956,488 | 25 | 49 |
| L1 | [2,16] | 253,215,271 | 31 | 108 |
| L1 | [16,24] | 66,378,864,186,623 | 43 | 181 |
| L1 | [24,n/m] | 756,096,749,875,757 | 77 | 377 |

The sampling of d marks appears only in the proof of (2). The
trials still use the common maximizing sublist. The nonnegative
weighted score and 280-bit reserve per trial are as in RadiusCut.
Together with the L2 bound at 590 marks from RadiusCut, the
failure probability for the marked-list statements is at most
(763 + 715 + 326) · 2⁻²⁸⁰ < 2⁻²⁶⁹. Duplicate evaluation points
require their own allowance.

## A draw reduction and its cost

Keep the domains, 20 extra positions and 26-window selector policy
training procedure. L0 at 90,500 is just below the optimistic
14-draw threshold of 90,548. A 14-draw ticket has threshold
713,595,219,742 and expected mandatory work of 25.85 million
trials on its own. The original L0 ticket price needs 78,859
marks. The holdout reprices all Merkle widths, retaining the
existing minimum of 229 bits, and subtracts 224 fixed bytes for
one fewer L0 row. Each row below uses 50,000 samples.

| L0 draws | Seed | Mean bytes | Mean mandatory | Mean total | 99th percentile total |
|---|---:|---:|---:|---:|---:|
| 15 | 769071 | 35,376.99 | 1.370 M | 23.188 M | 28.292 M |
| 15 | 2950122 | 35,376.89 | 1.373 M | 23.149 M | 28.288 M |
| 14 | 769071 | 35,257.62 | 27.218 M | 34.949 M | 121.221 M |
| 14 | 2950122 | 35,258.54 | 27.219 M | 34.948 M | 120.922 M |

The 15-draw mean is 35,376.94 bytes, down 56.66 from RadiusCut.
Keeping L1 at 6,750 marks gave 35,407.56 bytes on these seeds.
The 14-draw mean is 35,258.08 bytes. The extra 118.86 bytes saved
come with roughly 51% more mean work and over four times the
99th-percentile work. Keep 15 draws for now. Neither simulation
establishes verifier or secure-step timing.

## A necessary threshold for the search tail

Use 28,300,000 trials as a reference budget, just above the two
observed 99th percentiles for 15 draws. For a one-draw reduction
on each layer separately, require the probability of exceeding
the budget on mandatory work alone to be at most 1%. This is a
design screen under the independent geometric search model.
Optional work can only increase the exceedance probability.

| Layer | Draws tested | Current m | Exceedance at current m | Largest passing m | At that m | At m+1 |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 14 | 90,500 | 35.088% | 81,408 | 0.99963% | 1.00042% |
| L1 | 11 | 6,550 | 83.552% | 4,871 | 0.99215% | 1.00248% |
| L2 | 8 | 590 | 98.728% | 272 | 0.96321% | 1.09168% |

The checker [radius_tail.py](../radius_tail.py) uses the same wire
thresholds and 20 extra positions as the holdout, updating the
draw-dependent switch price for the selected layer. For threshold
t_i let p_i = t_i/2⁶⁴. Use one transient state per mandatory search.
In each trial state i stays put with probability 1−p_i or advances
with probability p_i. Drop mass on leaving the last state. For
this upper bidiagonal matrix T and budget B the probability of
unfinished work is the first component of Tᴮ times the all-ones
column. Binary powering rounds every nonnegative matrix or vector
product both down and up at scale 2¹²⁸. The resulting bounds lie
strictly on one side of 1% at each tested boundary. Increasing m
cannot raise a ticket threshold, so binary search locates the last
passing integer. The figures in the table are rounded for display.

This makes the remaining L0 gap 9,092 marks even before reserving
optional trials. The 26-window mean screen alone misses that gap.
