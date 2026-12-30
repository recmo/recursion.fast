# A single rounded block per length

The measurements below use the earlier fee and search grid. The
[current replay and costs](RadiusPipeline.md#from-cells-to-endpoint-signs)
use the exact seven-bit fee and the rational tilt in the grid search.

Keep the same frequency cells and [pair algebra](RadiusJump.md).
Use scale Z = 2⁷² for block products. Only round down. At a single
draw store the floors of Z(1−y) and Zy. For a product of pairs store

    floor(ac/Z),    floor((ad+bc)/Z).

In particular add the two contributions to the second coordinate
before extracting its diagonal and shifting. Additions and integer
weights stay exact. The empty power is (Z,0).

## A uniform allowance

Use the sum of the two coordinates as norm. All stored coordinates
are lower bounds. Let e(n) = 4n−2 for positive n, e(0) = 0. In
units of the last place the errors of the power H and sum S satisfy

    error(Hₙ) ≤ e(n),     error(Sₙ) ≤ n e(n).

Indeed the stored norm is bounded by the true norm, at most one
for a power and n for a sum after rescaling. At length one each
coordinate loses at most one unit. At a join of positive lengths a,b
the product error before rounding is at most the first error times
the second norm plus the second error times the first norm. Rounding
costs at most two more units. For powers this gives e(a)+e(b)+2.
For the sum Sₐ + Hₐ Sᵦ it gives

    a e(a) + b e(a) + b e(b) + 2 ≤ (a+b)e(a+b).

For a range of length r ending at b, multiply H when entering the
range by Sᵣ. The same argument bounds the error by r e(b), including
the case of an empty prefix where multiplication is exact. This
one bound holds for either the first coordinate or the sum of both.
The indexed sum is only used from below, so needs no correction.

Convert to the existing unit U = 10¹¹ only at a consumer. For a
stored value x and allowance E use floor(xU/Z) from below and
ceil((x+E)U/Z) from above. Since 6250 e(6250) U < Z, even the
largest sum needs less than one unit of extra allowance before
rounding. Fixed shifts suffice throughout the block recurrence.

[RadiusBinaryBlocks.lean](RadiusBinaryBlocks.lean) checks the error
induction for an arbitrary join tree. [RadiusBinomial.lean](RadiusBinomial.lean)
identifies its exact values with the binomial sums and proves the
interval and unit conversion bounds.

## Convert tails straight to their final scale

For the two tail sums and their first and last values, the range
check immediately divides the converted values by d = 10⁴. Put
P = U/d = 10⁷. For every nonnegative integer x,

    floor(floor(x P d / Z) / d) = floor(x P / Z),
    ceil(ceil(x P d / Z) / d) = ceil(x P / Z).

The first identity is Euclidean division. For the second, either
side is at most an integer m exactly when x P d ≤ Z m d. Apply
it to x plus the entire error allowance. Thus both directions
can use P and one shift from the start. Keep U on the indexed
sum because the curvature debit precedes the final division.
The history multiplier also simplifies since P/500 = 20,000
exactly. These identities remove ten packed divisions at
each endpoint across both thresholds (eight conversions and two
history multipliers). They preserve every integer
score and all existing interval covers. [RadiusReciprocal.lean](RadiusReciprocal.lean)
checks the scalar identities.

## Packing without per-lane division

Write aᵢ for the integer obtained by reading the four binary digits
of i in base three. Store 16 values at positions aᵢ in base B = 2²²⁴.
A power coordinate is at most Z. The other factor is a power, a sum
or a weighted sum. Even after offsetting the weights at a join it is
below 2⁹⁷, since the total weight is at most 6250·6249/2. Thus each
ordered pair contributes less than 2¹⁷⁰ even when adding two products.
All 256 contributions together are below B. This gives one carry
check independent of how many terms land at the same position.

At position 2aᵢ only the pair (i,i) contributes, by the ternary
digits. Shift right by 72 and keep the low 98 bits at each such
position. Multiply by Σⱼ B^(40−aⱼ), shift right by 40 base digits,
then keep the low 98 bits at each aᵢ. Indeed 2aₖ−aⱼ = aᵢ implies
k = j = i by the same digit argument. The second product has even
smaller coefficients. The shifts therefore implement the stated
floors, including the single floor on the sum of two products.

[RadiusDigits.lean](RadiusDigits.lean) proves extraction and masking.
[RadiusAlign.lean](RadiusAlign.lean) proves the packed sum of products
under the cross-term bound using [RadiusPositions.lean](RadiusPositions.lean).
[RadiusPackedPair.lean](RadiusPackedPair.lean) deduces the two-coordinate
product from the two input mass bounds. Propagating those bounds
throughout a concrete packed evaluator remains part of integration.

## Cost and replay

The Python [replay](radius_binary_blocks.py) keeps the existing cells,
cuts and weights. With binary rounding alone, 30,925 of 31,066 L0
scores and 22,986 of 23,274 L1 scores changed relative to the
decimal calculation. Including the [rational tilt](RadiusRationalTilt.md)
changes 31,056 and 23,217 scores respectively against that same control.
After [removing the band debit](RadiusBand.md), 31,065 and 23,269
scores differ from the control. Every active score matched a scalar evaluation on the unpacked
columns, and every score stayed positive.

The [join](radius_binary_kernel.py) and [range](radius_binary_range_kernel.py)
benchmarks measure Lean type checking on synthetic packets, subtracting
the median zero-work control. Power doublings cost 0.066–0.075 ms and
full doublings 0.208–0.248 ms. The latter include the power. The
original range test included conversion to decimal units and cost
1.60–1.72 ms per batch. With direct conversion, the median costs
on batches of 8 and 16 were 1.63 and 1.60 ms respectively. The
two-stage binary control in that run took 1.85 and 1.54 ms.
All 22 outputs per range agreed with the two-stage Python targets
for the synthetic packets. These small samples overlap, so the
[projection](RadiusPipeline.md) takes no additional timing credit
for the simpler arithmetic.
