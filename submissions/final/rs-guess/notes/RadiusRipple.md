# Keeping unequal hit probabilities in the pool

Use the experiment, label definition and distinctness condition of
[RadiusPool](RadiusPool.md), with n = 2,490,368, k = 101 and m = 510.
Keep the list cap at 2⁷⁶. The change below affects the estimate for
the number of marks hit by at least two predecessors. It allows hotter
marks to earn extra credit even when the chosen pool extends outside
the fractional prefix.

## Conditional variance

Fix the current label U and the number i of predecessors. Take all s
marks on U with frequency yⱼ ≥ w, with w between 10⁻⁸ and the lower
cutoff of the band. Thus k ≤ s ≤ m. Erase predecessor rows equal to U
and thin each remaining hit independently to give its site marginal
pⱼ = yⱼ − 10⁻⁸ per row. This is feasible because the sublist size M
is at least 10⁸, and the marginal after erasure is yⱼ − 1/M.
Each row still hits at most k sites.

Write u(x) = Pr[Bin(i,x) ≥ 2], vⱼ = u(pⱼ), and Z = Σⱼ vⱼ/s.
Let X count the sites with at least two surviving hits. Then X ≤ L
for the original late count L. Conditional on U,

    E X = sZ,      Var X ≤ k Σⱼ vⱼ(1−vⱼ) ≤ ks Z(1−Z).

To see this, write qⱼₗ for the one-row joint hit probability and
Vⱼ = vⱼ(1−vⱼ). Ignore deterministic sites in the variance sum.
For positive one-row correlation ρ, we have ρ ≤ qⱼₗ/√(pⱼpₗ)
since 1−√((1−pⱼ)(1−pₗ)) ≤ max(pⱼ,pₗ) and qⱼₗ ≤ min(pⱼ,pₗ).
Use the [one-draw identity](../Radius.md#5-a-single-variance-calculation-for-both-hit-thresholds)
with the thinned row bits. Each increment has a nonnegative coefficient
because one more hit can only help. Its covariance with the increment
at another site is therefore nonpositive for ρ ≤ 0. For ρ > 0 it is
ρ times the product of their conditional standard deviations. Sum
over draws and apply Cauchy–Schwarz to obtain at most ρ√(VⱼVₗ).
Thus by the arithmetic-geometric mean inequality the covariance is
at most

    qⱼₗ (Vⱼ/pⱼ + Vₗ/pₗ)/2.

Sum over ordered pairs including the diagonal, using Σₗ qⱼₗ ≤ kpⱼ.
Concavity of v(1−v) proves the last inequality.

## A chord in the mean probability

For each fixed s, use the two lower bounds from RadiusPool with
Z in place of its common late probability. With g = s−k these are

    R₁(Z) = kZ + min(k,g) g Z(1−Z)/s,
    R₂(Z) = (sZ + k − √(s(s−k)Z² − skZ + k²))/2.

R₁ is concave. Use R₂ only for 3s ≥ 4k, when the discriminant
sk²(4k−3s) is nonpositive and the square root is convex. Both
equal k at 1. Let z ≤ u(w−10⁻⁸) be the rounded lower endpoint.
Choose c,d with d ≥ 0 so c+ds is below the larger eligible bound
at z for every integer s. For each s choose the winning function
at z and take its chord to 1. This avoids assuming that a maximum
of concave functions is concave. For z < 1 set

    γ = (k−c−dm)/(m(1−z)).

Then γ ≥ 0 and γs ≤ (k−c−ds)/(1−z) since s ≤ m. Consequently

    E[min(L,k) | U] ≥ c + ds + γ Σⱼ (vⱼ−z).

Use γ = 0 for z = 1. A coupling of the i rows gives
vⱼ ≥ u(yⱼ)−i·10⁻⁸. Choose a pivot h at least u(w) and at least
min(1,z+i·10⁻⁸). The positive part (u(y)−h)₊ vanishes outside
the pool and is bounded by vⱼ−z inside. Averaging over U gives

    E min(L,k) ≥ c + md E_* 1[y ≥ w] + mγ E_* (u(y)−h)₊.

Here E_* weights sites by y/m. The rank, repair, and first-hit
terms remain those of RadiusPool.

## Numerical certificate

Run `python radius_blend.py 2 --ripple` with assertions enabled and
a C compiler. The [driver](../radius_blend.py) reads the
[trial weights](../radius_ripple2.json) using the same threshold encoding
and 10⁻⁴ grid for z as RadiusPool. It rounds mγ down and h up.
In [the interval kernel](../radius_clip.c), a negative stored pivot
encodes −1 minus the rounded pivot for this increasing positive part
on both sides of the prefix. Its minimum on an interval is at the
lower endpoint.

| Width range | Minimum sublist size | Bands | Trials | Trials using the pool |
|---|---:|---:|---:|---:|
| 1 to 2 | 132,894,273 | 35 | 77 | 9 |
| 2 to 42 | 2,126,308,369 | 37 | 159 | 84 |
| 42 and up | 413,526,577,916,788 | 84 | 687 | 505 |

All 156 bands have positive lower bounds. The smallest is .00028329
rounded down, on [272770,283259] in units of 10⁻⁸ in the last range.
Setting γ to zero there gives −.43231 with these same weights.
The union bound is **923 · 2⁻²⁸⁰** for exceeding 2⁷⁶ labels, at a
marked radius of **99.97952%**.

## Size model

Run `python radius_move.py --ripple --extra`. The two 200,000-sample
holdouts use 64,000 / 5,600 / 510 marks plus 20 positions per layer
for repeats, 14/11/9 draws and 71,827,453 commitment permutations.
Minimum widths remain 230/234/233 bits. The L2 ticket rises to
56,007,432,298,616. The geometric model bounds mandatory exhaustion
by 7.97 · 10⁻¹⁷ and the tail at 28.3 million trials by .00007314
for mandatory work or .00015334 with the bounded optional policy.

| Seed | Mean bytes | Mean trials | p99 trials rounded up |
|---:|---:|---:|---:|
| 571019 | 34,212.63 | 22,333,791 | 27,239,109 |
| 820173 | 34,212.57 | 22,337,245 | 27,238,768 |

The mean is **34,212.60 bytes**, 1,444.60 above 32 KiB. Neither
holdout reached the target. Running without `--extra` gives individual
one-draw screens of 45,081 / 3,907 / 239 marks at the same domain
lengths. Verifier and secure-step times have not been measured.
