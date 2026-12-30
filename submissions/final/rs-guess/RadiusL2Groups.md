# A mean for each block of predecessor counts

Use the [quartic selection proof](RadiusChecks.md#l2-with-the-same-fresh-rank-test)
and the [checked prices](RadiusL2EntrySound.lean). Keep the original 590 marks,
76 list bits and public failure bound 326·2⁻²⁸⁰. The compact witness uses
9 narrow and 134 wide trials. The [union bound](RadiusL2Regions.lean)
therefore needs only 143·2⁻²⁸⁰. Of these trials, 38 use trimming and
need the following grouping. Take one positive clipping parameter d
per block.

## Pay for two variances

Write vᵢ(x) for the probability of at least two successes in i draws
at rate x. For a threshold band [l,h] and a frequency cell [x,y], put

    Vᵢ = vᵢ(z),   Lᵢ = vᵢ(l),   Hᵢ = vᵢ(h),   x ≤ z ≤ y.

Let A = 101/590, C = 20399265707270/10¹⁶, J = 13/25, and
e = 2752512/(4·590·N). Use the same side p = 0 or 1 throughout a block.
The clipping gain is (V+A)/2 − d/4 − B/(4d), where

    B = (1−A)V² − AV + A² + e + C(1−L)²
        − (1−J)p(V−H)₊² − A(1−p)(L−V)₊².

Average over the block. The two subtracted terms can be evaluated at
the means, since E(X₊²) ≥ (EX)₊² by Cauchy and X ≤ X₊.
For each remaining square use Var(X) ≤ (max X−min X)²/4, obtained
by centering at the midpoint. Thus the average gain is at least the
gain at the three means with e increased by

    ((1−A) ΔV² + C ΔL²)/4.

For counts a through b−1 take ΔV = v_{b−1}(y)−v_a(x) and
ΔL = v_{b−1}(l)−v_a(l). Monotonicity in the count and in the
success rate makes these valid spreads. Round the mean of L down
and the mean of H up. Both moves can only reduce the gain.
Finally the [endpoint inequality](RadiusL2Band.lean) reduces the
mean of V to the two endpoints of its enclosure. Multiply by b−a.

## Two boundary powers

For i ≥ 1 and x > 0 put Tᵢ = (1−x)^(i−1)(2+(i−2)x).
Then Tᵢ−Tᵢ₊₁ = x(1−vᵢ(x)), hence

    mean V(x) = 1 − (Tₐ−Tᵦ)/((b−a)x).

At zero the mean vanishes. Keep count zero as its own singleton,
including its clipping debit. Divide the other counts at the distinct
rounded values of 1+(t−1)(j/g)² for j from 0 to g = min(G,t−1).
The band selects a budget G from {2,4,8,16}.
Choose d by rounding the mean of the old parameters down to units
of 10⁻⁸. The block bound needs only positivity. For the interpolation
bound below the checker also verifies d ≥ 149/1000 for every block.

## Interpolate the outside score

On a positive outside interval [x,y], multiply the whole score by the
frequency z before interpolating. This makes the dual charges and
fixed prices affine. If a term of the resulting function has second
derivative bounded above by C, its chord lies at most C(y−x)²/8 above
it. Divide by z ≥ x to obtain a uniform debit. Thus the smaller
endpoint score minus the sum of the debits works on the whole cell.
Use the original interval calculation for the first cell at x = 0
and for the inside score.

For a pair trial of length t and price P ≥ 2, the reward on the hit
count has nonpositive second differences except at zero, where the
second difference is P. Differentiating the binomial mean twice gives
t(t−1) times the mean second difference over t−2 draws. The second
derivative is therefore at most P t(t−1)(1−x)^(t−2).
See [binomial differentiation](RadiusL2FastBern.lean) and
[the pair chord](RadiusL2FastChord.lean).

A trimmed trial uses the bound (c+2b+3r)t(t−1), with pair, linear and
clipping prices c, b and r. The first two terms follow by differentiating
the probability of two hits and the expected count on two or more hits.
For the last term the outside clipping gain has a supporting line of
slope in [−2,2] at every V in [0,1]. Apply this line at Vᵢ(z) before
interpolating z times the gain. The absolute second derivative of
z Vᵢ(z) is at most 3i by the one-hit and two-hit binomial bounds.
The debit coefficient summed over i is at most ∑ 6i = 3t(t−1).
This [supporting-line proof](RadiusL2FastMask.lean) also covers the
hinge where the second derivative of the clipping gain may jump.

[Integer rounding](RadiusL2FastRound.lean) includes the trial weights
and rounds each debit upward. [The final bound](RadiusL2BandSum.lean)
sums these inequalities before dividing by the frequency.

## Numerical check

The [compact witness](radius_l2_compact.py) selects trial parameters
from the original 78 bands in `radius_cut2.json`. To find it, we merged
nearby bands and used linear programming on sampled frequencies to
choose weights, dual prices and fees. We removed trials and reduced
the block budgets where the directed bounds still passed. The integer
parameters record the result, so reproduction needs no optimizer.
Each selected trial is priced again for its new population and band.

The [integer checker](radius_l2_group.py)
uses directed powers, the two block endpoints above and the prices
of the Lean tables. It bisects cells on the two sides until the weighted
minimum is strictly positive. It then greedily enlarges cells while
preserving those lower bounds. The kernel rechecks each final cell,
so neither search relies on monotonicity of the computed bound.
The 41 bands use 2,185 final cells and 310 blocks across 46,108
predecessor positions. Lean checks the [two variance bounds](RadiusL2Block.lean),
[directed endpoints](RadiusL2BlockEndpoints.lean), [boundary
identity](RadiusL2Boundary.lean), [integer lower bound](RadiusL2Piece.lean)
and [coverage of all counts](RadiusL2Partition.lean).

The generator supplies only parameters, cuts and claimed lower bounds.
Lean derives the actual block means [from exact fractions](RadiusL2MeanFraction.lean).
For the pair credit it factors (1−x)^(t−16) out of the binomial masses
through 16, with natural subtraction in the exponent. The
[running sum](RadiusL2Binomial.lean) accumulates both their cumulative
mass and the weighted cost of that mass, applying the common power
only at the end. [Cell coverage](RadiusL2CoverCells.lean) checks that
adjacent chunks join, including the first and last endpoints.

## Reproduce the certificate

Run `python radius_l2_bands.py /tmp/l2-bands` to inspect the 41
generated Lean proofs and the two files joining them. The generator
uses only the Python standard library. The [local build](radius_local.py)
generates them in its own work directory when given `--l2-tables`.
From this directory with the repository's development shell and built
Mathlib checkout, run

    python radius_local.py ../../../.lake/fastcert --wide --l2-tables

[RadiusL2.list_probability_590](RadiusL2Final.lean) applies to any
array length up to 2,752,512. The 19-block model uses 2,490,368.
The proof counts every completion of a bad smaller array as a failure
in the larger space and cancels the number of completions.
For the combined bound follow the [three-layer instructions](RadiusWide.md#reproduce).
