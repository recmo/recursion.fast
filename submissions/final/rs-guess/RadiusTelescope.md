# Two boundary powers per predecessor range

For a fixed endpoint y put p = 1−y. A range consists of predecessor
counts f through b, with f ≥ 1 and r = b−f+1. Define

    Pᵢ = pⁱ,    Oᵢ = i y pⁱ⁻¹,    Mᵢ = Pᵢ + Oᵢ.

The two tail sums in the [group argument](RadiusWide.md) are
r−A and r−B, where A = Σ Pᵢ and B = Σ Mᵢ over the range. The
indexed term is I = Σ (i−f) Oᵢ. All three are determined by

    y A = P_f − P_{b+1},
    y B = P_f − P_{b+1} + M_f − M_{b+1},
    y I = B − M_f − (r−1) M_{b+1}.

Indeed Pᵢ−Pᵢ₊₁ = y Pᵢ and Mᵢ−Mᵢ₊₁ = y Oᵢ. The first two
equations follow by summation. Weight the second difference by
i−f and sum. Each interior M has coefficient one, and the final
boundary has coefficient −(r−1). This proves the third equation,
including r = 1. Substitution gives

    y² I = P_f − P_{b+1} + p M_f − (1+(r−1)y) M_{b+1}.

## Directed arithmetic

At y = 0 return A = B = r and I = 0. Otherwise two powers
p^(f−1) and p^(b−1) also give both individual boundary tails at
f and b. Multiply the first power by p and by p+fy to obtain
P_f and M_f. Multiply the second by p² and by p(p+(b+1)y)
to obtain P_{b+1} and M_{b+1}. This works at y = 1, including
the convention p⁰ = 1.

All coefficients of the first power in the three numerators are
nonnegative, and all coefficients of the second are nonpositive.
Use a lower bound for the first power and an upper bound for
the second to obtain lower bounds. Reverse the choices for upper
bounds. Divide only at the end. Exact integer arithmetic with
a common denominator avoids cancellation, including near zero.

This is an alternative to [binary block sums](RadiusJump.md).
It keeps the same leaves, trials and agreement bounds. The kernel
cost of large powers and the cost of divisions near zero determine
whether to use it in the final checker.

## Exact calculation on the frequency grid

For a grid index x let Y = 10¹⁰, y = x/Y and a = f−1. Define

    P(i) = (Y−x)ⁱ (Y−x),       M(i) = (Y−x)ⁱ (Y+i x).

These are the numerators of Pᵢ₊₁ and Mᵢ₊₁ over Yⁱ⁺¹. Since
a+r = b, give both boundary values denominator Yᵇ⁺¹ by multiplying
the left ones by Yʳ. For x > 0 set

    A′ = P(a)Yʳ − P(b)
    B′ = A′ + M(a)Yʳ − M(b)
    C′ = Y A′ + (Y−x) M(a)Yʳ − (Y+(r−1)x) M(b).

The three quantities are A = A′/(xYᵇ), B = B′/(xYᵇ) and
I = C′/(x²Yᵇ). All numerators are nonnegative by the original
sums. Compute the subtractions in the integers and round only
the final ratios. The last individual boundary at count b also
uses P(b−1) and M(b−1). One can obtain the powers at b by
multiplying the powers at b−1 by Y−x.

Lean proves the [telescoping equations](RadiusGroupTelescope.lean),
[denominator clearing](RadiusGroupBoundary.lean), [integer ratios
and bounds](RadiusGroupExact.lean) and [directed columns](RadiusGroupExactFields.lean).
The scalar checker uses these equations. The older binary block
construction is still useful for packed arithmetic.

## Eliminate the range and cut tests

The interpolation proof requires outward rounding and sufficient
allowances for the two curvatures. Choose the allowances by the
[direct formulas](RadiusGroupEvaluator.lean). Every quotient in
the upper bounds rounds up. For a minimum it suffices that each
candidate is valid, including the curvature cap when the left
frequency is positive. The [construction proof](RadiusGroupConstruct.lean)
only needs the first predecessor count and range length to be
positive. It has no depth limit on the powers.

For the variance contribution, take the two signed distances F
and G from the rounded total to the enclosing lines, measured
in units of 10⁻¹¹. The required integer spread v satisfies

    F G ≤ r v 10⁸.

Choose v = ⌈max(0,F G)/(r 10⁸)⌉. This works with either sign
of each distance and needs just one rounding. For the indexed
term choose the floor of (2⌊10¹¹ I⌋−3g r(r−1))/20000, where g
is the integer third-curvature allowance. This avoids separate
rounding of the triangular number. The [tick proof](RadiusGroupTickProof.lean)
discharges these bounds and both cut bounds uniformly. The
[checker](RadiusGroupCheck.lean) now tests interval limits, positive
range indices and the two final signs.
