# A frequency-scaled auxiliary score

This is an alternative to the [five rounded corrections](RadiusBlocks.md).
Keep the same 28 rows, crossing brackets, trials, prices and clipping
argument. For each fixed crossing it suffices to show that its site
score F(y) is positive whenever 0 < y ≤ 1. Prove this by checking

    G(y) = y F(y) > 0.

Divide by y **before** averaging over sites. This order preserves
the dual inequalities and the choice of trial. The formula for G
extends to y = 0 without division. Checking the extension at zero
is sufficient and may be stronger than necessary.

## Three polynomial inputs

For t = n+1 and p = (1−y)ⁿ the three site inputs now read

    H = hₜ = 1 − (1+n y)p
    T = y D(t) = t y − 2 + (2+(n−1)y)p
    Y = y H.

The formula for T follows by multiplying the geometric sum identity
by y. Take H,T,Y identically zero for t ≤ 1. A pair column uses H,
a prefix column uses T and a two-hit column uses Y. The constant
becomes linear, the support term becomes ρ−y and the frequency
constraint becomes y²−a y. There are no reciprocal or geometric
sum evaluations. The debit lines still use bounds on H.

## A single signed correction

On [l,h] let Δ = h−l and write y = (1−θ)l+θh, u = θ(1−θ).
Let E be the chord minus the value at y and δp = p(l)−p(h).
For an arbitrary function f, expansion gives

    E(y f) = y E f + u Δ (f(h)−f(l)).

The [power recurrence](RadiusAuxPower.lean) gives u V ≤ E p ≤ u U.
For n ≥ 1 it suffices to take

    U = n Δ (1−l)ⁿ⁻¹ − δp
    V = max(0, δp − n Δ (1−h)ⁿ⁻¹).

These follow by induction on n, including l = 0. No division by
u is needed. Apply the multiplication identity to get

    E H = n u Δ δp − (1+n y) E p
    E T = (2+(n−1)y) E p − (n−1)u Δ δp
    E Y = y E H + u Δ (H(h)−H(l)).

For upper bounds on E H and −E H in units of u use respectively

    A = n Δ δp − (1+n l)V
    B = (1+n h)U − n Δ δp.

For E T and −E T use

    C = (2+(n−1)h)U − (n−1)Δ δp
    D = (n−1)Δ δp − (2+(n−1)l)V.

For E Y use max(l A,h A)+Δ(H(h)−H(l)). For −E Y use
max(l B,h B)+Δ(H(l)−H(h)). Each upper bound may be negative.
Multiply each by the magnitude of the corresponding coefficient,
choosing the direction from its sign. Add the frequency price times
Δ² since E(y²) = u Δ². Denote the resulting sum by W. The constant
and linear terms have zero error. Thus E G ≤ u W ≤ max(0,W)/4.
It suffices to check 4 G > max(0,W) at both endpoints. Take the
positive part only after summing, so negative errors can offset
positive ones.

## Integer units

Use M = 10¹⁴. At an endpoint Z in units of M, bound M(1−Z/M)ⁿ⁻¹
using the existing lower power and its upper allowance. Multiply
both bounds by M−Z to enclose M²p directly. This step is exact.
It works at Z = 0 as well as Z = M. Bound δp by subtracting
opposite endpoint bounds. In these units U,V have scale M²,
H,T,A,B,C,D have scale M³ and Y and its two error bounds have
scale M⁴. Multiply the H,T columns by M before accumulation.

Compute the debit ranges as in [the two-block proof](RadiusBlocks.md),
rounding directly to the debit grid from the unrounded hit bounds.
For the previous tail the same power enclosure suffices. The signed
constant already contains one factor of M. Multiply it by Z M².
Round M⁴ρ down once for the support price. The left and right
endpoints, their common correction and the final two comparisons
then use only integer sums and products after the grid choices.

## Replay and scope

Run `python radius_scaled.py` from this directory. The exact integer
replay checks 18,719 cells for L0 and 5,360 for L1. Across 503
crossings this is 24,079 cells, down 1,281 (5.1%). The shared tree
has 2,327 nodes. There are 82,482 distinct interval and length pairs
with t ≥ 2, using 55,356 distinct endpoint powers. All trial choices,
agreement thresholds and modeled transcript bytes are unchanged.

[RadiusScaled.lean](RadiusScaled.lean) checks the polynomial
identities, the signed chord inequalities and the implication from
the two endpoint tests. Its positivity lemma only requires G = y F
at the positive site under consideration. At zero G can have a
nonzero constant from the support price. [The fraction tests](test_radius_scaled.py)
use direct sums of two-hit probabilities. The scaled integer rounding
and its connection to the collected trial score still need Lean proofs.

### Kernel cost

Add `--aux-scaled --replay` to the [local build](RadiusPipeline.md#reproduce).
The [paired probe](radius_scaled_kernel.py) takes 1,024 evenly spaced
entries from the sorted distinct triples (l,h,t) with l > 0 and t ≥ 2
in the scaled replay. Both methods compute five corrections from
these same triples. Lean checks the outputs of each against its own
Python reference. The scaled probe adds a bias to represent signed
values in natural arithmetic. This checks the sampled results only.

| Kernel replay | Run 1 | Run 2 | Run 3 | Median |
|---|---:|---:|---:|---:|
| Five rounded corrections | 832 ms | 837 ms | 873 ms | 837 ms |
| Five scaled corrections | 772 ms | 777 ms | 782 ms | 777 ms |

The median saving is 7.2% on this calculation. Extrapolating the
scaled sample once per distinct triple would cost about 63 seconds
for just the errors, assuming similar costs at zero. This excludes
debit ranges, score assembly and coverage. It also assumes full
reuse across crossings. The simpler algebra alone cannot establish
that the full certificate fits the competition budget.
