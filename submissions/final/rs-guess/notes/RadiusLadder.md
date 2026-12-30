# A 65,000-agreement bound at fixed list size

Use n = 12,582,912 independent uniform draws from the field of size
2⁶⁴, and polynomial tuples of degree below k = 24,838. Outside
probability **4,198 · 2⁻²⁸⁰**, any common table has at most **2⁷⁷**
distinct tuples each marking m = 65,000 agreements. Require distinct
locations on the union of marks. The labels, table and marks can all
depend on the draws. Extension-field coefficients are allowed.

This increases the marked radius from [99.47548%](RadiusSplit.md)
to **99.48343%**. The protocol keeps the additional allowance for
20 repeated positions.

## Reducing the auxiliary list bounds

The adaptive experiment in [RadiusClosure](RadiusClosure.md) pays for
enumerating possible shortened polynomials in a slot. A smaller bound
on their number saves bits at every use. For example, at excess
g = 40,000 we can now use dimension 22,600 and pay 790 bits. The
previous row had dimension 21,600 and cost 3,892 bits.

Use the first 23 auxiliary rows of [RadiusLift](RadiusLift.md) and
then the 22 rows of [the new table](../radius_ladder.json) in file order.
Each new row gives g, dimension j, integer L and the crossing
certificates of RadiusLift. Set v = j+g, a = j/v, p = v/n, N = 2⁴⁸.
For a row with b bits the checker verifies

    b ≥ 48,    N ((a + 1/N)/p)^L < 2^b.

If more than 2^b labels each mark v agreements, maximize the entropy
objective with η = 1/L and atom cap 1/N. The uniform law is feasible.
At any capped atom the gradient, up to a common constant, is at most
ln(a + 1/N) + (ln N)/L by root counting. This is strictly below
ln p + (b ln 2)/L, a lower bound for the average gradient. Moving
weight from the capped atom to one above average would improve the
objective. Thus no cap is active. Only the second derivative estimate
of [RadiusSpectral](RadiusSpectral.md) is needed here. We have
E y ≤ a because N > v, and E(p/y) ≤ 1 as usual.

### A smaller variance bound later in the sample

For i predecessors let u be the probability of at least two successes
in Bin(i,y). Let X be the fraction of marks on the next label with
two or more predecessors. Conditional on the previous labels write
S for its mean. The spectral estimates give

    Var X ≤ η/4 + Var S,
    Var S ≤ η E [u(1−u)y/(1−y)].

For i ≥ 2 the expression in brackets is at most
y(1−y)^(i−2)(1+(i−1)y), with the upper limit used at one.
This is at most 2y by Bernoulli's inequality. For i ≥ 3 it is
also at most 3/i. At i = 3 use y(1−y) ≤ 1/4. For i ≥ 4, the
first term y(1−y)^(i−2) is at most 1/(i−1). The second term is
maximized at y = 2/i and is at most (i−1)/i², since
(1−2/i)^(i−2) ≤ 1/4 by applying Bernoulli to its reciprocal
before squaring. The sum is below 3/i. For i below two X is zero.

In the crossing proof, group consecutive predecessor counts into
intervals [s,t). Use the variance upper bound

    V = (1/4 + min(2a, 3/s))/L

with 2a for s < 3. If μ = E X, the expected clipped fraction
is at least min(μ,a) + J(|μ−a|), where

    J(d) = (d − √(d² + V))/2.

This follows from Cauchy–Schwarz. J is increasing and concave on
the entire real line. Use the same crossing functions as RadiusLift
for a lower estimate of the argument in expectation. Precisely, if
the crossing is c,d, use u_c−u_t when t ≤ c, u_s−u_d when s ≥ d,
and zero otherwise. Apply Jensen and add the resulting negative
correction directly, with no further constant error charge.
This permits L = 120 or 140. The checker rounds V upwards and
uses an upper integer square root.

The trial scores, occupancy distributions and crossing tests are
otherwise those of RadiusLift, with the branch-specific rates of
[RadiusSplit](RadiusSplit.md). Give ordinary sampling probability
1/4 and the two branches for each earlier row 1/128 each. At most
48 rows fit, and the factor of two for accidental matches still
fits the eight-bit debit. There are 1,628 additional trials.

## Allow a nonzero cost at the clipping threshold

For the main bound revert to the full-simplex maximizer with η = 1/10.
Apply [RadiusTilt](RadiusTilt.md) with initial atom bound 1/30,000.
The [three trials](../radius_ladder_tilt.json) give E z < .29 with
z = y exp(3(.383−y)). The upper bounds for the two tenth-power
exponents are 3.83 and 6.18. The integer tests imply

    δ ≤ 2⁻⁷⁷ (E z / p)¹⁰ ≤ E z / (.29 · 480,000),

where δ is the label collision probability and p = m/n. Use the
deletion cost of RadiusSplit with this linear bound.

Let x be the number of late hits, B = min(k,x). In one slot choose
a nonnegative integer loss D in bits. For each excess interval
ending at h let f(h) be the best credit at its right endpoint
among the ordinary chord and rows available at its left endpoint,
including the branch-specific gain. Use the same test for
nonnegative intercept at zero excess as RadiusSplit. Take

    β ≤ min_h (f(h) + D) / h.

Then the slot credit beyond its base odds is at least

    β (x−B) − (D/k) B.

Indeed below k the expression is nonpositive. For x ≥ k the
supporting line has intercept −D and right endpoint at most f(h).
Concavity of the selected row on the analytically extended interval
from zero through h proves the claim where that row applies. Thus
subtract D/k from the coefficient of B, rounding the deduction up.
The checker verifies the remaining coefficient is positive. Both
clipping and the deletion bound use this reduced coefficient.

This change lets a slot pay a small cost near k in exchange for
better credit on a long run of excess hits. Taking W as small as
two gives weight 48/49 to shortening in the rank calculation,
up to rounding. This helps long trials where few slots still
need the rank allowance. All parameters are fixed before sampling.

## Verification and selector impact

Run `python radius_slots.py --ladder` with assertions enabled,
NumPy and GCC. The [driver](../radius_slots.py) checks the auxiliary
chain, the small trials and the [main certificate](../radius_ladder.jsonl.gz).
The last field of each slot group is D. The remaining fields,
centered corrections and 23 bands are as in [RadiusSlots](RadiusSlots.md).
For every leaf the positive pointwise inequality contradicts the
nonpositive expectation of the combined trial scores and constraints.

The 313 leaves use 1,583 main trials, including 398 with W = 2 and
1,396 with a nonzero D somewhere. Adding 984 earlier auxiliary
trials, 1,628 new ones and three small trials gives 4,198.
With [L1](RadiusStride.md) and [L2](RadiusTop.md), the total is
46,900, below 2¹⁶.

Run `python radius_move.py --ladder --extra`. With 14/11/9 draws
and 65,000 / 6,200 / 530 marks, the first ticket is 5,183,127,239,415.
Minimum widths are 230/232/233. The commitment work stays at
71,827,453 permutations. Mandatory exhaustion is below 4.02 · 10⁻³⁴.
The mandatory tail at 28,300,000 trials is at most .000543241.
The tail including optional windows with limits 22/23/25 is at most
.003555186 in the independent geometric model.

| Seed | Mean bytes | Mean trials | p99 trials rounded up |
|---:|---:|---:|---:|
| 571019 | 34,339.63 | 23,189,287 | 27,243,859 |
| 820173 | 34,340.34 | 23,194,304 | 27,244,462 |

The two 200,000-sample holdouts average 34,339.99 bytes. No sample
reached 32 KiB. These estimates do not measure verifier time or
secure-step time. The single-draw screens in
`python radius_move.py --ladder` give 45,016, 3,869 and 235 marks
respectively. These targets apply one reduction at a time.
