# A 14-draw L0 bound from slot-dependent probabilities

Let n = 12,582,912 and sample n independent uniform elements of the
field of size Q = 2⁶⁴. Use distinct locations on the union of the
marks. Except with probability at most **3,311 · 2⁻²⁸⁰**, every
common table has at most **2⁷⁷** distinct polynomial tuples of degree
below k = 24,838 each marking m = 67,322 agreements. Tuples over
an extension are allowed. The table, labels and marks may follow
the draws.

This raises the unrestricted marked radius from 99.44290% to
**99.46497%** and meets the [14-draw screen](RadiusHinge.md).
The result uses two choices that are fixed before sampling any
locations. The first pair can have a different probability at
each second-hit time. The probability of a subsequent hit can
also vary from slot to slot. This lets the counting experiment
charge early and late hits differently even on the same site.

## The sampling law

Suppose a larger list exists. Use any maximizer of the entropy
objective with η = 1/10. Write y for a site's marking probability
and E for the site law giving each positive site mass y/m. Take
a = k/m and p = m/n. By [RadiusTilt](RadiusTilt.md), outside three
trial exceptions the probability that two independent labels are
the same is below 1/N with N = 1,410,000. Hence E y < a by root
counting. Indeed E y is the expected fraction of common marks,
at most (k−1)/m plus the repeat probability. Also E(p/y) ≤ 1 by
counting sites. No support or balance condition is imposed on y.

## A prior indexed by slot

Use t slots indexed from 1. Index the last t−1 slots by their
number i of predecessors. All logs below are in bits. At each
site independently assign mass q_i to **each** pair of first
hits ending in slot i+1, the earlier hit being any of the i
predecessors. Leave the site empty with the remaining mass

    e = 1 − Σ_i i q_i > 0.

A site whose pair has already occurred is eligible for a late
hit. At slot i+1 use rate r_i on all eligible sites. As in
[RadiusClosure](RadiusClosure.md), a location is exposed only
on the second hit, and all eligible locations are already known.
The assignment of first pairs leaves every subsequent decision
available for the adaptive rank argument there. In particular the
earlier hit is fixed before exposure and the late rate in one
slot need have no relation to the rate in another slot.

Let d_i be the number of second hits in slot i+1 and L_i its
number of late hits in a distinct sample. Write

    B_i = min(k,L_i),    A_i = min(k,L_i+d_i),
    F = log(Q/(k+W)),    P = log(Q/W),    K = (t−1)k,
    R_i = log(r_i/(1−r_i)),    b_i = log(1−r_i).

Use the first 23 auxiliary rows of [RadiusLift](RadiusLift.md),
costing 984 trials. Set θ to (P−15)/49 rounded down at scale
2²⁴. Apply its chord calculation separately for each i at odds
R_i, and take β_i to be the smaller of this slope and the supplied
positive cap. Any decrease in slope is valid since L_i−B_i ≥ 0.
Inside a slot all eligible rates agree. There is no unequal-rate
shift term. The eight-bit branch debit of RadiusLift suffices.

The lower score for a distinct sample is

    n log e − P K − 8t − t log(nt+1)
      + Σ_i [ a_i d_i + β_i L_i + c_i B_i + c_A A_i ],
    a_i = F + log(q_i/e) + Σ_{j>i} b_j,
    c_i = F + R_i − β_i,     c_A = P−F.

Indeed each occupied site supplies rank price F and replaces
empty mass by its specific pair mass. Its Bernoulli zero factors
begin in the following slot, so a_i includes precisely the indicated
suffix. In each slot the contraction of the rank weight gives
F(B_i−A_i)+P A_i, the retained late hits contribute R_i B_i,
and shortening gives β_i(L_i−B_i). Keep the conservative sequential
debit t log(nt+1). The supermartingale calculation in RadiusClosure
therefore bounds the probability of a score above 280 by 2⁻²⁸⁰
per trial outside the shared auxiliary exceptions.

To use iid samples, replace repeat labels by unused labels with
no marks. Deleting one mark from a site can remove the pair or
move its second hit later. In the latter case the old third hit
becomes the new second hit. Among all late counts at most one
unit disappears, at its own slot. The counts of marks with one
predecessor also lose at most one unit in total, since precisely
the first mark is omitted from those counts. The same loss bounds
apply after clipping. Consequently the loss per deletion is at most

    max(0,max a_i) − min(0,min a_i) + max β_i + max c_i + c_A.

The checker verifies this is at most 160 and that the clipping
coefficients are positive. Subtract 160 m binom(t,2)/N for repeats
and 280 for the threshold.

## Centered corrections using both signs

For each slot use u = Pr[Bin(i,y) ≥ 2] for B_i or the corresponding
one-hit tail for A_i. Let μ = E u. Let C be any vector of site
functions with E C ≤ 0 coordinatewise. For any center z in [0,1]
and nonnegative vectors λ and ρ, set

    D = max(0, u−z−λ·C, z−u−ρ·C),
    J = 2zu−z² + D².

Then E D ≥ max(μ−z,z−μ) and Jensen gives **E J ≥ μ²**.
This permits different corrections on the two sides of the
center and includes the one-sided tests of RadiusHinge.
Use J in the three clipping estimates there, with η = 1/10
and the tenth-power quadratic minorants from RadiusTilt.

For the other terms, E[d_i]/m is the site average of
i y (1−y)^(i−1) because a second hit requires exactly one
predecessor. The mean L_i/m is the site average of the two-hit
tail. Thus each trial has a pointwise lower score whose average
after the debits is nonpositive.

## Finite contradiction

Use 23 bands of width .27 for E log(a/y), which lies between
zero and log(a/p) by the two site inequalities. Clamp y below by
10⁻¹⁰ in this log and allow 10⁻⁶ in the lower band constraint
as in RadiusSpectral. Branch on signs of expected two-hit tails
minus thresholds. The vector C consists of the two oriented band
constraints and the oriented cuts along the path. Normalize each
trial score by K. At each leaf combine the scores with nonnegative
weights and add nonnegative multiples of p/y−1, y−a, and the
entries of C. This expression has nonpositive expectation.
The integer checks show strict positivity on all 0 < y ≤ 1.

The tree has 432 leaves and 2,324 trials. Adding 984 auxiliary
trials and three for the repeat bound gives the claimed exception.
Together with [L1](RadiusStride.md) and [L2](RadiusTop.md), this
uses 46,013 trials, below 2¹⁶.

## Checking the certificate

Run `python radius_slots.py` with assertions enabled, NumPy and
GCC. The [driver](../radius_slots.py) checks RadiusTilt, the auxiliary
chain (including its unused final row), the tenth-power minorants,
the prices and deletion bound. It builds the [integer interval
kernel](../radius_slots.cpp) with undefined-behavior traps and reads
the [compressed tree](../radius_slots.jsonl.gz). The full check visits
1,836,988 intervals across the 432 leaves.

Each line gives the lower and upper band index and one tree. Cuts
and dual weights have the RadiusHinge encoding. A trial gives its
weight, t, W and consecutive groups. A group gives the number of
slots, q in units 10⁻¹⁵, r in units 10⁻⁸, the B and A clipping
records, and the cap on β in units 2⁻²⁴. The pair mass applies
to each possible earlier hit. The slot price a_i changes even
within a group. Starting from its first price, subtract b_i each
time to advance one position.

Each clipping record gives the tangent or quadratic code from
RadiusHinge, the center in millionths and two sparse lists of
constraint indices and coefficients in millionths. Indexing
begins with the upper band constraint at zero. The checker uses
the lower endpoint of every oriented constraint in both corrections.
For the first deviation use the upper tail and for the second
use the lower tail. Take the positive maximum before squaring.
Use the upper tail in 2zu since z ≥ 0.

The directed interval conventions are those of RadiusHinge,
with the additional enclosure for i y (1−y)^(i−1) formed by
multiplying the endpoints for the two factors, capping the upper
bound at one. Use the lower or upper endpoint according to the
sign of a_i. In the chord calculation round the odds upward, in
the positive multiple of B_i round them downward. Round P upward
only in the combined cost −P(K−Σ A_i). Floor the normalized
score before multiplying by the positive trial weight.

## Selector cost with one fewer draw

Run `python radius_move.py --slots --extra`. Use 14/11/9 draws
at 67,322 / 6,200 / 530 marks, with the same 71,827,453 commitment
permutations. The L0 ticket is 3,171,357,754,909. Minimum widths
are 229/232/233 and removing one L0 row saves 224 fixed bytes,
leaving 16,344 before siblings. The mandatory nonce exhaustion
bound is below 4.02 · 10⁻³⁴.

The mandatory tail at B = 28,300,000 trials is at most
.009994578014. A 25-window policy without further limits gave
p99 above B on both holdouts. To control this tail, train the
25-window policy and allow an optional search only while total
work so far is strictly below 18, 20 or 25 windows, respectively,
at the three stages. A window has H = 2²⁰ trials.

If there is no optional window, overflow requires mandatory work
above B. Otherwise group executions by the stage of the last
optional window. For a stage with limit w, the cost through that
window is below (w+1)H. Overflow then implies that the mandatory
suffix following that stage costs more than B−(w+1)H. This is a
subset bound using the unconditional suffix law. No independence
from the decision to stop at that stage is required. Add the first
two suffix bounds to the mandatory bound. The last suffix is empty.
The resulting upper bound is **.009996504713** in the independent
geometric model.

| Holdout seed | Mean bytes | Mean trials | p99 trials rounded up |
|---:|---:|---:|---:|
| 571019 | 34,409.28 | 23,372,602 | 28,291,262 |
| 820173 | 34,408.79 | 23,389,536 | 28,286,748 |

Each holdout has 200,000 samples. The mean is 34,409.04 bytes,
333.65 bytes below RadiusHinge and 1,641.04 bytes above 32 KiB.
No sample reached 32 KiB. These estimates do not measure verifier
or secure-step time. The probability bound is close to the 1% limit.

## What another draw would require

Run `python radius_move.py --slots` to screen each reduction in
isolation. Each number is the largest agreement threshold meeting
the mandatory 1% tail test when the other two layers keep their
draw counts. The rows after the first assume further L0 improvements.

| L0 marks before reduction | 13 L0 draws | 10 L1 draws | 8 L2 draws |
|---:|---:|---:|---:|
| 67,322 | 45,016 | 3,108 | 172 |
| 66,000 | 45,016 | 3,796 | 229 |
| 64,000 | 45,016 | 3,904 | 238 |
| 60,000 | 45,016 | 3,951 | 242 |

The L1 and L2 targets depend strongly on the remaining L0 work.
For example a reduction of 1,322 more L0 agreements would raise
the one-draw L2 threshold from 172 to 229. Combining multiple
reductions requires a joint tail calculation.
