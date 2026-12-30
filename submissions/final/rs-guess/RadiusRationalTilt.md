# A rational collision test

The measurements below use the earlier fee and search grid. The
[current replay and costs](RadiusPipeline.md#from-cells-to-endpoint-signs)
use the exact seven-bit fee and the rational tilt in the grid search.

Keep the atom thresholds, cuts and collision denominators from
[§4](Radius.md#4-choose-the-law-once). Change only the function whose
mean selects the side of the cut. For both layers set D = 4096 and

    a(y) = 1 + 3(y−T′)/D,    g(y) = 1/a(y)ᴰ,    z(y) = y g(y).

All denominators are positive for y ≥ 0 since T′ ≤ 1. On the marks
of each label Eᵤ y ≤ T′, so Eᵤ a ≤ 1. The same AM–GM bound as for the
auxiliary rows gives ∏ a ≤ 1. Thus ∏ z ≥ ∏ y on every label. The
moment comparison applies to z as before. No approximation to an
exponential enters this argument.

## One supporting line

For positive a,b, the square (a−b)² ≥ 0 gives a/b ≥ 2−b/a.
Bernoulli's inequality at a/b−1 gives

    1/bᴰ ≥ (1/aᴰ)(1−D(b−a)/a).

For y = (1−t)l + th this gives the lower tangent to g at l.
For the upper chord use the same inequality at y with b = a(l)
and b = a(h). Average with weights 1−t and t. The linear terms
cancel. This works over the whole frequency interval including zero.

## Integer columns

With Y = 10¹⁰, S = 10¹³, and integer coordinates L = Yl, H = Yh,
write B = DY, A(X) = B + 3(X−YT′). Compute once per distinct X

    F(X) = floor(S Bᴰ / A(X)ᴰ).

Then F(X) ≤ S g(X/Y) ≤ F(X)+1. The upper pair for S g uses
U = F(L)+1 and V = F(H)+1. The lower pair uses F(L) and

    F(L) − ceil(3D (H−L) U / A(L)).

Multiply these lines by y. For the lower line take the products at
the endpoints since the slope is nonpositive. For the upper line add
(U−V)(h−l)/4 to both products. This bounds the excess of the product
over its chord, exactly t(1−t)(U−V)(h−l). Divide by S and round out
to the score units. Only one natural power ratio per coordinate is
needed. The old exponential evaluator can still generate candidate
cells. Every accepted score must be checked again after substitution.

## Verification and cost

[RadiusMoment.lean](RadiusMoment.lean) checks the product bound and
the collision implication. [RadiusRationalTilt.lean](RadiusRationalTilt.lean)
proves both lines from Bernoulli's inequality and accounts for the
product gap. [RadiusTiltFloor.lean](RadiusTiltFloor.lean) supplies the
integer floors and the rounded debit. [RadiusTiltScore.lean](RadiusTiltScore.lean)
reduces the final outward rounding to four signed integer inequalities.
For endpoint X with lower coefficient E and upper coefficient K check

    lower · Y S ≤ P X E,
    P [4 X K + (U−V)(H−L)] ≤ upper · 4 Y S,

where P = 10⁷. The signed lower coefficient may be negative.
The theorem `columns_sound` discharges all four inequalities directly
from Euclidean division, using ⌈a/b⌉ = −⌊−a/b⌋ for upper bounds. The
[Python replay](radius_pipeline.py) checks these inequalities at both
endpoints of all 866 L0 and 951 L1 cells.

The [packed replay](radius_pipeline.py) retained every cell, cut and
weight. All 31,066 L0 and 23,274 L1 scores were positive. These are
Python integer checks. The Lean lemmas quantify over an arbitrary cell.

The two covers use 448 and 493 distinct coordinates. The original
[diagnostic generator](radius_tilt_kernel.py) compares the four
signed outputs of Lean's `columns` with the Python integers on each
of the 1,817 cells. All 7,268 equalities passed with `decide +kernel`.
Group 32 cells into a single conjunction to keep declaration overhead
small. This gives 57 declarations. For a paired measurement, each
run used one pinned core, Lean with `-j1 --profile`, strict implicit
settings and a compiled module output.

| Group size | Wall time | Profiled type checking |
|---:|---:|---:|
| 1 | 124.11 s | 3.76 s |
| 32 | 3.35 s | 1.18 s |

The wall time difference includes substantial system time in the
first run. It does not predict comparator speedup. A separate attempt
to name every coordinate equality was stopped after 200 seconds.
The grouped diagnostic recomputes the columns directly. It requires
no stored intermediate values. The current diagnostic includes the other four common pairs as well.
The test data stay outside the certificate. See [reproduction commands](RadiusPipeline.md#reproduce).
