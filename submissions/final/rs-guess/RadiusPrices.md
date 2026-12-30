# Integer prices for the main proof

The measurements below use the earlier fee and search grid. The
[current replay and costs](RadiusPipeline.md#from-cells-to-endpoint-signs)
use the exact seven-bit fee and the rational tilt in the grid search.

This section belongs between the [trial witness](RadiusPipeline.md)
and the [endpoint calculation](RadiusCoarse.md). It uses the same
two layers, the same witnesses and the same agreement. There are two
independent simplifications. Log prices have short integer certificates.
Clipping coefficients can be rounded before adding different trials,
so their denominators never have to be combined.

## Certify a lower logarithm with three table entries

Let D = 2²⁴. For positive integers a,b we want a lower price for
log₂(a/b) in units of 1/D. Supply a natural number p with bias 64D.
It suffices to show

    2^p b^D ≤ (2⁶⁴ a)^D.

These enormous powers occur only in the specification. Write
p = Dq + i + 256j + 65536k with bytes i,j,k. For w = 1,256,65536
store a table T_w of 256 integers. With S = 2⁸⁰ require

    2^(w i) S^D ≤ T_w[i]^D.

Now check just one inequality for a price,

    b · 2^q T₁[i] T₂₅₆[j] T₆₅₅₃₆[k] ≤ 2⁶⁴ a S³.

Raising to D, multiplying the three entry bounds and cancelling
S^(3D) proves the specification. Interchanging a,b and negating
the resulting lower price gives an upper price. This is how the
negative shortening term uses the same lemma as the positive term.

### One invariant for the tables

To certify an entry v ≥ S start with e = ⌊log₂⌊v/S⌋⌋ and
z = ⌊vS/(2^e S)⌋. More generally, for a ratio A/B ≥ 1 and
precision R > 0 start with the integer log of ⌊A/B⌋ and
z = ⌊AR/(2^e B)⌋. After t steps maintain

    R ≤ z,     2^e z B^(2^t) ≤ R A^(2^t).

Set u = ⌊z²/R⌋. Replace (e,z) by (2e,u) if u < 2R, otherwise
by (2e+1,⌊u/2⌋). Both choices keep z at least R. Squaring the
previous inequality and using uR ≤ z² proves the new inequality.
No upper error estimate is needed. After 24 steps on v/S, require
e ≥ wi. Each table entry is checked once, independently of how the
generator chose it.

[RadiusLog.lean](RadiusLog.lean) proves the invariant, all three
table lookups and the implication from the executable comparison
to the integer power inequality. The Python generator uses integer
square roots and rounds up, with 88 bits per stored entry. A bad
table fails validation. The checker needs no square root operation.

### Which prices are checked

For each group let q be the pair mass, E the remaining empty mass,
and r the late-hit probability. The [Lean witness](radius_witness.py)
recomputes E from the group lengths and pair masses. It checks all four
ratios q/E, 1−r, r/(1−r) and (1−r)/r. Validity of the masses and
group lengths is checked separately. For rational inputs the scale of
each mass cancels in its ratio. There are 23,308 comparisons on L0
and 23,464 on L1. The proof checks that the proposed prices are safe,
without requiring the largest safe integer.

The same witness checks three more ratios per trial. These give a
lower price for Q/(k+W), an upper price for log₂(Q/W) by inversion,
and a lower price for the empty mass. The
[shortening checks](RadiusShorten.md) additionally verify the tilt,
gain and binomial prices. The minorant table and assembly of the final
score remain separate obligations.

## Collect coefficients with a bounded denominator

Use the notation of the [clipping formula](RadiusCoarse.md#one-square-for-the-group-mean).
Here P = 10⁷, z denotes the integer center in units of 1/P,
and η = e/500. Represent the constant, linear coefficient and
nonnegative curvature after centering as C/L, B/L and H/L.
The contribution for r indices and tail sum T then has the form

    (r C + B T − H (V + r R²)) / L,

where V includes both spread and history and R is the corrected
residual. All three kinds of clipping use this one expression.

* For the chord take (C,B,H,L) = (0,k,0,m).
* For a conditional quadratic with raw integers c,b,h representing
  c/P, b/10⁵, h/10⁵, take L = 10⁵P² and

      C = 10⁵Pc + h z²,  B = P(bP−2hz),  H = hP².

* For the second moment let d > 0 be the width in units of 1/P.
  Write v = (500−e)m². Then

      C = v z² − 500(kP−dm)²,
      B = P(1000dm² + (1000k−em)mP − 2vz),
      H = vP²,  L = 2000dPm².

These identities follow by expanding the centered quadratic. In
particular the moment constant before centering is
−(k/m−d/P)²/(4d/P). Keeping the square avoids any subtraction
of separately rounded terms.

For trial weight w and length t take s = 100w and N = D(t−1)k.
Let p be the linear price of the tail after rewriting the exactly-one
probability, and γ its clipping price. Before adding other groups,
floor the following four signed coefficients with denominator NL,

    sm · (γrC, pL+γB, −γH, −γrH).

These multiply 1,T,V,R² respectively. Each multiplier is nonnegative
at the true frequency. The same rule independently floors the fee
s·fee/N and the indexed coefficient −sm·miss/N. Thus the whole sum
is a lower bound. Only after adding the rounded linear coefficients
does one select the appropriate endpoint according to their sign.
In particular the proof never needs a perturbed endpoint sum to be
nonnegative. A stored positive debit is the negative of a signed
floor, which equals the upward rounding of its magnitude.

[RadiusCollect.lean](RadiusCollect.lean) proves the centering identity
after clearing denominators and the four-term rounding inequality
for nonnegative integer multipliers with a common scale. The paper
argument extends the same componentwise inequalities to nonnegative
real multipliers. The [replay](radius_collect.py) needs just integer
arithmetic. Both layers retained their previous numbers of accepted
cells, and all 54,340 packed endpoint scores matched their scalar
counterparts under the new rounding rule.

## Reproduce

    lean -j1 RadiusCollect.lean
    lean -j1 RadiusLog.lean
    python radius_log_table.py
    taskset -c 3 python radius_witness.py
    python radius_slots.py --core --pipeline --cover-lean
    python radius_slots.py --rungs --pipeline --cover-lean

## From group logarithms to a trial price

Write b(x) for log₂ x. A directed comparison 2ᵖ Bᵁ ≤ Aᵁ
gives p/U ≤ b(A/B) by monotonicity on positive numbers. If A was
shifted left by 64 bits, subtract 64. Use this rule for the pair
ratio, the miss probability and the odds. In the rank comparison
invert the ratio and negate its lower bound. If d and r are the
two positive mask masses, the miss probability is d/(d+r) and
the odds are r/d, so b(d/(d+r)) = −b(1+r/d).

Let F be the lower field price, P the upper rank price, ℓ the
lower odds price and λ an upward rounding of D/k. Use

    a = F + pair + σ,   cᴬ = P−F,   c = F + ℓ − β − λ.

Both checks for c follow from λ ≥ 0 and kλ ≥ D. They account
for the loss without branching on the late count. Add the lower
miss price to σ when moving one slot earlier. A group of h slots
with common prices therefore needs only h times the miss price
to update the suffix.

For the empty mass the grouped check accumulates an integer numerator.
At starting index i a group of length h and common pair weight w adds

    w h (2i+h−1)/2 = Σ_{j<h} (i+j) w.

Multiplying both sides by two proves integrality and the equality
even for odd h. Concatenating groups adds consecutive ranges, starting
at index one. Slot zero has zero weight in the sum regardless of its
assigned group. Thus when the final index is t, dividing the remaining
mass by the common denominator gives exactly the normalized empty
probability of the t-slot experiment.

## Two endpoint tests for every group

The [deletion bound](RadiusDeletion.md) needs upper bounds on aᵢ
and βᵢ−aᵢ, and a common bound for each of the clipping prices.
Work backwards through the groups, keeping the suffix S of all
later groups. For h slots at miss price w ≤ 0 the last pair price
is A = F + pair + S. Slot j, numbered from zero in this group, pays

    aⱼ = A + (h−1−j)w.

Consequently it suffices to check A ≤ H and
β−(A+(h−1)w) ≤ G−H. The two clipping prices are constant over the
group. Pass S+h w to the preceding group. This proves the cap for
an arbitrary index without enumerating the slots. Copy the first
paid price into slot zero, whose contribution vanishes. The three
integers supplied per trial are H, G and the upper bound for the
second clipping price. The first clipping price is always P−F.
All comparisons use integers with common denominator 2²⁴.

## One inequality at the selected leaf

At the chosen law, write Tⱼ for the expected trial score less 280
and the repeat charge. Use the directed lower price of the empty
mass in this expression. The exception theorem gives Tⱼ ≤ 0 outside
the union of the trial events. Let Kⱼ = (tⱼ−1)k. Each signed path
constraint Cᵢ already satisfies E Cᵢ ≤ 0. With nonnegative dual
weights d and trial weights w the only inequality still required is

    0 < E [Σᵢ dᵢ Cᵢ] + Σⱼ wⱼ Tⱼ / Kⱼ.

A positive pointwise lower bound for this combined expression suffices.
This permits rounding coefficients and summing them across trials
before taking endpoint bounds. Individual trial integrands need not
be supplied. A leaf with no trials uses only the first term.

## Unsigned evaluation of the same two tests

Set J = 64U and store the nonnegative suffix debit T = −S.
The logarithm word p already includes J, so the last pair price
is f+p−J−T with f the scaled integer field price. Let H′ = H+J
and u = J−missLog ≥ 0. Check H′ ≥ 0 once. The endpoint tests are

    f+p ≤ H′+T,
    β+H′+T+(h−1)u ≤ G+f+p.

Then pass T+h u on to the preceding group. For the clipping price
put v = J+β+ceil(DU/k) and test

    v ≤ f+oddsLog ≤ clip+v.

This keeps the per-group arithmetic in natural numbers. The proof
relates its suffix to the signed suffix by induction. No subtraction
is truncated because h ≥ 1 and missLog ≤ J are both checked.
