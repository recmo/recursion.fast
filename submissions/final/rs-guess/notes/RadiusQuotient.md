# Location constraints that survive coefficient changes

This gives positive lower bounds for the rank **after** removing the
image of the polynomial coefficient matrix. They apply at the balanced
ordinary agreement targets under the same frequency and correlation
conditions as [RadiusHermite](RadiusHermite.md).

Use that note's notation and list model, including its distinctness
assumption, and let J be the rank in [RadiusJacobian](RadiusJacobian.md).
Thus J = rank [A | B] − rank A with A the anchored coefficient matrix
and B the location derivative matrix. Below γ measures slope agreement
between two independent labels conditioned on marking the same site,
averaged with the mark weights. The frequency tolerance is relative
to m/n and R is the mean positive correlation of the mark indicators.

Except on an event of probability below 2⁻²⁷⁸ across the three rows,
every qualifying list of more than 2⁷⁷ tuples has the following
properties. Each pair (t,J) means that some t distinct labels admit a
scalar projection with at least that rank. The samples may differ.

| Layer | m | Tolerance | Max R | γ below | Smaller sample (t,J) | Larger sample (t,J) |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 48,902 | .01 | .001 | .565 | (850, 1,266,923) | (2,317, 2,459,244) |
| L0 | 48,902 | .001 | .001 | .530 | (850, 1,667,343) | (2,317, 3,017,638) |
| L1 | 3,065 | .00001 | .00034 | .790 | (6,501, 58,670) | (13,001, 150,387) |

## A second way to describe a saturated label

First improve the upper bounds on γ. Use the same t, q, r and thresholds
for enabling flags as in RadiusHermite. Add a bit per label to choose
between its old description and a new one. The new option is used only
when neither kind of flag is enabled. Both options retain every first
and second hit on sites of multiplicity at least two. Consequently the
identity of the first hit and the classification of every retained late
hit are unchanged even when different labels choose different options.

At a label with a late hits of which c match the first slope, put
h=k/2. If c ≥ h, keep any h of these matching hits and require both
value and derivative on each. There are exactly k interpolation
conditions. The new option needs no individual flags. The dimension
argument of RadiusHermite still applies since all these locations are
algebraic over earlier coefficients. The number of choices is at least
2^[β₂(c−h)] with β₂=.95 rounded down in units of 2⁻²⁴, by the chord
bound for log₂ choose(c,h).

Let L=log₂(r/(1−r)), F and β be as in RadiusHermite, and use the same
rounded lower bounds throughout. The prior on masks charges L bits
of log weight per hit plus terms independent of the late hits. All
other labels being fixed, the change in the lower score before the
new selector bit is

    F(k−min(a,k)) + L(h−min(a,k))
        + β₂(c−h) − β(a−k)₊.

Indeed in the old expression the multiplicity bonus per label is
β(a−k)₊. For a<k the first two terms sum to −Lh+(F+L)(k−a).
For a≥k they give −Lh. Thus the improvement is at least

    G + β₂(c−h),      G = −Lh − β(m−k) > 0.

Using the old option for c<h, the gain before the bit is at least
(β₂+G/(m−h))(c−h)₊. The choices giving the multiplicity bonuses
multiply across labels. The options can be fixed before choosing
the actual retained subsets. This avoids counting any one pattern
twice for the same option string.

Under the hypothesis γ ≥ g use E c ≥ mgu as in RadiusHermite, with
u the lower probability of at least two earlier hits. Convexity
gives the expected bonus using (mgu−h)₊. Charge t bits for the
option string, including labels with flags. The directed score
bounds for the three proposed g are 886,715, 962,438 and 373,558
bits. On repeated samples the improved expression is still bounded
by 128tm, by the same rank and prior bounds applied to the chosen
options. Thus a distinct sample would attain more than 280 bits.
Markov and the union over three trials give the stated exception.

## An ordered minor of the augmented matrix

Take any ordered distinct sample, anchor the first label, and use rows
comparing each hit after the first to the first hit of its site.
Use a scalar projection preserving distinctness and every nonzero
slope difference of interest. For a label with i predecessors let
a_i and b_i count its late and second hits. Let d_i count the second
hits with slope **different** from that of the first hit.

Take a location column and its second-hit row for each of the d_i
pivots. Each is nonzero and the columns have disjoint row supports.
Clear those columns from the remaining rows. Any affected row belongs
to a later label than the pivot. Thus in the current label's own
coefficient block its remaining rows still evaluate that polynomial
at distinct sites, and they have zeros on all later blocks. Select
min(k,a_i+b_i−d_i) rows there. The Vandermonde property and block
triangularity give independent rows in the coefficient columns after
clearing. Adding the pivot rows and subtracting rank A ≤ (t−1)k gives

    J ≥ k + sum_{i=0}^{t−1} min(d_i,a_i+b_i−k).

The i=0 term is −k. The checker drops the initial positive k.

## Averaging the rank

Use independent sampling with replacement and the bounds u,v from
RadiusHermite on the probabilities of at least two and exactly one
earlier hit, respectively. Then E d_i ≥ mv(1−g). For any λ in [0,1],

    min(d_i,a_i+b_i−k)
      ≥ λd_i − (k−a_i−(1−λ)b_i)₊.

This follows from d_i ≤ b_i. Conditional on the current label,
(a_i+(1−λ)b_i)/m averages increasing functions with values 0,1−λ,1.
Its conditional mean is at least u+(1−λ)v. Its conditional variance
averaged over the current label is at most R/4 by the same correlation
argument as in RadiusHermite. Hence with x=k/m−u−(1−λ)v the expected
summand divided by m is at least

    λv(1−g) − (x+sqrt(x²+R/4))/2.

The checker takes λ near 1+(u−k/m)/v clipped to [0,1], which balances
the two terms when v is positive. Directed rounding also handles v=0.
The sum of the combinatorial summands is at most n even with repeats,
since every site supplies at most one second hit. Their expected
contribution on repeats is below one by n choose(t,2) < 2⁷⁷. Thus
some distinct sample attains at least the floor of the lower bound.
This step requires no additional probabilistic exception on domains.

## Size of the remaining gap

Run `python radius_quotient.py` and `python radius_hermite.py` with
assertions enabled. The last two checks of the first script use the
full-mask count of RadiusJacobian with W=3k and no singleton credit.
Sufficient ranks there are 8,918,139 at t=850 on L0 and 4,881,122
at t=6,501 on L1. These are sufficient thresholds for that argument,
not necessary ranks. The lower bounds above are too small to exclude
the lists. The larger samples also have larger mask costs. This gives
no new ordinary draw count and does not address L2.
