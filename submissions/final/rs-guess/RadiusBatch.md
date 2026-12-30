# Sixteen endpoint inequalities in one integer

This is an evaluation lemma for the [coarse proof](RadiusCoarse.md).
The [binary recurrence](RadiusBinaryBlocks.md) now supplies the block
inputs. The decimal recurrence below remains a comparison point.
The tree, directed input bounds, agreement and trial count stay the same.
Only the final test of the collected score changes. Group endpoints
from the same leaf in batches of 16, repeating the last endpoint to
fill a short batch. All coefficients are then common to the batch.

## Remove the last division

For a mean enclosed by L,U, center z and constraint lower bounds C,
let D = 10⁶ and let g,j be the two nonnegative integer correction
vectors in units of 1/D. Work in the existing integer mean units.

    p = D(U−z) − g·C
    q = D(z−L) − j·C
    R = max(0,p,q)

Monotonicity gives R/D as an upper bound on the corrected residual.
The scalar implementation rounds this up to an integer. Instead,
multiply the whole inequality by D². For affine part A and nonnegative
square prices w the sufficient test becomes

    S = D² A − Σₛ wₛ Rₛ² > 0.

This saves two directed divisions per square. It can only reduce the
debit relative to the rounded test. All earlier directed bounds still
apply.

## A single sign mask

Write B = 2²²⁴, G = 2⁶⁰, H = 2²¹⁴. Read the four binary digits of i
as ternary digits to obtain aᵢ. Set tᵢ = B^aᵢ, E = Σ tᵢ, F = Σ tᵢ²,
and [x] = Σ xᵢ tᵢ. The only solution to aᵢ + aⱼ = 2aₖ is i = j = k.
Indeed neither side carries in base three, and the sum of two bits
is twice a bit only when all three agree. The [Lean proof](RadiusPositions.lean)
works by induction for any number of bits and also isolates the
mirror product below.

Compute the natural number

    Z = ((H−1)E + D²[A]) E − Σₛ wₛ [Rₛ]².

To justify the computation including its mixed terms, write each
Aᵢ = c + Σ bₗ xᵢₗ with −kₗ ≤ xᵢₗ < kₗ. It suffices to have a
common allowance C with

    |D² Aᵢ| ≤ C,      C + G² Σₛ wₛ < H−1.

Given 0 ≤ R < G, the contribution of the ordered pair i,j is

    H−1 + D² Aᵢ − Σₛ wₛ Rₛᵢ Rₛⱼ ∈ [0,2H).

The sum of **all** 256 coefficients is below 256 · 2H = 2²²³ < B.
This single bound rules out carries, even if several pairs have
the same exponent. It lets us use the same digit lemma as for the
block recurrence. At exponent 2aᵢ only the diagonal pair occurs,
so the digit is exactly H−1 + Sᵢ. Its H bit is set iff Sᵢ ≥ 1. Thus

    Nat.land Z (H F) = H F    iff    every Sᵢ > 0.

The subtraction is exact even for a failing score. To evaluate the
affine factor over naturals store columns [xₗ+kₗ], replace c by
c − Σ bₗ kₗ and add the bias and positive terms before subtracting
the negative terms. The same leaf bound makes the biased constant
and the whole factor nonnegative.

The [sign theorem](RadiusSign.lean) uses the implication from
the mask equality to positivity for any requested subset. It
allows arbitrary unused lanes within the same common bounds.
[RadiusResidual.lean](RadiusResidual.lean) proves the two-arm
maximum below. [RadiusEndpointSign.lean](RadiusEndpointSign.lean)
combines both results with [the affine bounds](RadiusAffine.lean)
and [the correction sums](RadiusArms.lean). It deduces the scalar
inequality at any selected lane from the mask equality, coefficient
limits and translated input bounds. Instantiating these premises
on the generated coefficients and the actual packet inputs is
still required.

### A common bound for every affine column

Translate the constant first, writing c′ = c − Σ bₗ kₗ.
The same numerical budget works for every leaf. Use at most 4096
linear terms and 4096 squares, |c′| ≤ 2¹⁴⁴, |bₗ| ≤ 2⁸⁰ and
wₛ ≤ 2⁶³. Every translated column lies between 0 and 2⁶³.
Either the positive or negative part of the linear sum is at most
4096 · 2⁸⁰ · 2⁶³ = 2¹⁵⁵. Consequently

    D² (2¹⁴⁴ + 2¹⁵⁵) < 2²⁰⁰,
    2²⁰⁰ + G² · 4096 · 2⁶³ < H−1.

Use 2²⁰⁰ for the affine allowance in the sign lemma. This also
proves that the translated constant plus the bias stays nonnegative
and the entire negative dot product can be subtracted without
borrowing between lanes. Only the coefficient sizes and counts
matter. No per-leaf absolute dot product needs to be evaluated.

## Compute the residuals over naturals

For −G ≤ xᵢ < G let y = [G+x] and v = y AND (G E). Then

    positive(y) = y AND (v − (v >> 60)) = [max(0,x)].

In each nonnegative lane the subtraction produces G−1, retaining
the low 60 bits. In every other lane it produces zero. The shift
lands on the units bit of each selected lane, so there is no borrow.

Use K = 2³² for the shifts of C,L,U and 2⁶² for the remaining
columns. The replay checks every input range. A stored center occupies 20 bits and is multiplied by ten.
Each side uses a three-bit count and 23-bit nonnegative weights.
For an index beyond the available constraints take the zero
constraint, encoded by K. This preserves the nonpositive-mean
condition. No index can select a column outside the constraint
list. Zero weights also preserve the same inequality.

Thus z < 10 · 2²⁰ and each weight sum is at most 7 · 2²³.
For either signed arm the absolute value is bounded by

    D(K + 10 · 2²⁰) + 7 · 2²³ K < G/2.

This is a property of the format. No separate per-slot check
of the weight sum is needed. After adding G, both arms lie
between G/2 and 3G/2, allowing the intermediate subtraction.
The following expressions have nonnegative results at every step.

    a = G − D(K+z) + K Σ g
    b = G + D(K+z) + K Σ j
    r = positive(a E + D[U+K] − Σ gₗ[Cₗ+K])
    [R] = r + positive(b E − D[L+K] − Σ jₗ[Cₗ+K] − r)

This uses max(0,p,q) = p⁺ + (q−p⁺)⁺. It needs no case split
on which correction wins in an individual cell.

## Evidence and remaining work

Run each command from this directory in the development shell with
the search dependencies available.

    python radius_slots.py --core --batch-lean
    python radius_slots.py --rungs --batch-lean
    python radius_batch_kernel.py

The [audit](radius_batch.py) runs alongside the original rounded
replay. It compares every diagonal digit against a signed scalar
calculation of S and checks strict positivity. The Lean option also
selects a full batch near 80 squares from each layer and checks the
sign mask by kernel reduction on supplied columns.

| Layer | Endpoints | Batches | Packed squares | Sample squares | Columns | Median kernel check |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 30,112 | 1,964 | 137,671 | 78 | 205 | 15.0 ms |
| L1 | 22,240 | 1,441 | 161,181 | 80 | 228 | 14.8 ms |

These were the earlier samples. For the current binary cover,
use `--prune-cover --batch-lean`. The two sample files alone
use 498,845 and 553,859 source bytes.
Literal input tables at this scale would exceed the 32 MiB Lean
source cap. A certificate must derive columns from compact witnesses,
share range computations and prove the evaluation lemmas above.
The samples only check the last mask equality.

### Cost of the correction words

The [throughput test](radius_batch_kernel.py) samples 64 squares
from the actual witnesses, half from each layer. It uses synthetic
input columns and checks the sum of the masked diagonal digits
against a scalar calculation. The original specialized formulas
inlined each coefficient and index. These took about 45–51 µs per
packed square. They omit the cost of evaluating the slot words.

Use [the combined build](RadiusPipeline.md#reproduce) with
`--word-cost` to include decoding and both indexed sums. Each run
uses the same 64 words on 0, 32 or 64 packets. The difference from
the zero-packet run covers the two corrected arms, maximum,
squaring, weighting and checksum. The coefficient selection and
the input columns still come from the diagnostic. This omits
deriving the real columns and the affine sum. These diagnostic
modules are excluded from the source and replay totals for the
prospective certificate.

The clean kernel replay took 1, 143 and 290 ms respectively.
After subtracting the control, 2,048 and 4,096 squares cost
69.3 and 70.6 µs each. An isolated replay of those checks took
1, 167 and 333 ms, or 81.1 µs per square. The
[projection](RadiusPipeline.md#from-cells-to-endpoint-signs)
uses the span of both runs. The input function in this test
computes synthetic fields directly from their indices. A linear
list lookup per correction is considerably slower.

## Deriving the block inputs

The same positions support repeated directed products in the
[block recurrence](RadiusJump.md). This keeps the original decimal
unit U = 10¹¹. Take J = 2¹⁴⁴. For nonnegative columns x,y with
xᵢ yⱼ + U < J for every pair, mask [x][y] with (J−1)F to retain
the diagonal products. Mixed digits are below 16J < B. Multiply
the masked number by Σ B^(40−aⱼ), shift right by 40 base-B digits,
then mask with (J−1)E. The result is [xy]. Indeed a contribution
reaches lane k precisely when 2aᵢ−aⱼ = aₖ, which again forces
i = j = k. The same 16J bound excludes carries in this product.

For a common positive divisor q use n = xy for rounding down and
n = xy + q−1 for rounding up. Take d = ⌈J/q⌉. Require **nq < J**
and **n < q · 2⁸⁰**. Then

    n/q ≤ nd/J ≤ n/q + n/J < n/q + 1/q.

The next integer strictly above n/q is at least 1/q away. Thus
⌊nd/J⌋ = ⌊n/q⌋ exactly. The quotient is below 2⁸⁰, so nd < 2²²⁴.
Multiply [n] by d, shift right 144 bits and mask with (2⁸⁰−1)E.
The shift cannot bring bits of the next digit into the mask.

The [Lean proof](RadiusReciprocal.lean) covers the exact quotient,
the shift, and the bound on the product before the shift.

The earlier sufficient condition n < J was incorrect. For example
with J = 2¹²⁰, q = 10¹¹ and n = q · 2⁶² + q−1 the old reciprocal
gives 2⁶²+1. The correct answer is 2⁶².

Here is a size invariant for the two main layers. For a nonnegative
pair use the sum of its coordinates as norm. At length t ≥ 1 put
M(t) = U + 4(t−1). The upper rounded last pair, sum and indexed sum
have norms at most M(t) times 1, t and t(t−1)/2 respectively.
This holds at length one. For a join of lengths a,b the rounded
pair product has norm at most the product of norms divided by U
plus three, one for each rounded multiplication. Since a+b ≤ 6250,

    M(a) M(b)/U + 3 ≤ M(a+b)

by 16(a−1)(b−1) ≤ U. For the right sum and right indexed sum
multiply this inequality by b and ab+b(b−1)/2 respectively, both
at least one. Add the left contributions to finish the induction.
Lower rounded coordinates obey the same bounds by monotonicity.
Thus the first operand is below 2U and the other below
6250² · 2U, sufficient even for mixed products. With q = U this
gives n < 2¹⁰¹, nq < 2¹³⁸ and n/q < 2⁶⁵. Handle length zero
separately by the identity block.

Group consecutive sorted frequencies into packets of 16. Within
a packet take the union of length requests before closing under
halves, separately for powers and full triples. The same induction
on length applies at every lane. Extra lengths in a packet account
for different requests at nearby frequencies.

| Layer | Packed full joins | Packed powers only |
|---|---:|---:|
| L0 | 3,225 | 17,296 |
| L1 | 4,366 | 15,890 |

The [product benchmark](radius_product_kernel.py) compares kernel
checksums with scalar directed recurrence results for 96 synthetic
frequencies, in six packets. For zero, six and twelve doublings
the median times were 2.89, 25.8 and 48.0 ms for full blocks and
2.65, 10.2 and 18.0 ms for powers. Subtract the control and divide
by 36 or 72 packet joins. Scaling to the counts above gives about
12 seconds for these joins with the corrected reciprocal.
This omits moving results from frequency order to leaf order.

The [packed range calculation](RadiusRange.md#packed-range-calculation)
now uses the same product and rounding lemmas. Sharing the arithmetic
across stages makes it worth reconsidering packed blocks if they can
feed the range calculation directly.
