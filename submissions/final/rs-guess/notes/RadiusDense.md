# A list bound for arbitrary dense regions

This removes the residual frequency assumption of
[RadiusRegion](RadiusRegion.md) for smaller regions. The values in
the region can be arbitrary. In particular there need not be a
reference polynomial agreeing there. All marks outside the region
may cluster. The list caps and the [target radii](../radius_target.py)
stay fixed.

Take n independent evaluation draws from a set of q = 2⁶⁴ distinct
field elements. Use distinct tuples of polynomials of degree below k
with m chosen marks each against the same table. Require distinct
locations on the union of the marks. All choices of table, labels,
marks and regions may follow the draws.

Except with probability below 2⁻²⁷², simultaneously in every row,
**for every B-site region fewer than (B−h+1) · 2²⁸ labels have at
least h marks in it**. In the last column d is a larger region size
for which the *average* number of marks is at most h−1/2 in any
list above the protocol cap. For example, on balanced L2 no set of
138 sites covers 101 marks on average.

| Layout | Layer | n | k | m | B | h | Trials | Margin ppm | d |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Balanced | L0 | 14,155,776 | 21,734 | 48,902 | 28,254 | 21,734 | 11 | 215,888 | 28,264 |
| Balanced | L0 | 14,155,776 | 21,734 | 48,902 | 21,734 | 20,647 | 13 | 151,110 | 21,740 |
| Balanced | L1 | 4,980,736 | 1,362 | 3,065 | 1,702 | 1,362 | 15 | 139,980 | 1,715 |
| Balanced | L1 | 4,980,736 | 1,362 | 3,065 | 1,362 | 1,321 | 16 | 360,689 | 1,369 |
| Balanced | L2 | 2,490,368 | 101 | 228 | 121 | 101 | 17 | 22,407 | 138 |
| Balanced | L2 | 2,490,368 | 101 | 228 | 101 | 99 | 20 | 258,149 | 111 |
| Larger middle | L0 | 13,893,632 | 21,734 | 47,815 | 28,254 | 21,734 | 12 | 100,302 | 28,264 |
| Larger middle | L0 | 13,893,632 | 21,734 | 47,815 | 21,734 | 20,647 | 13 | 24,966 | 21,740 |
| Larger middle | L1 | 5,373,952 | 1,362 | 3,269 | 1,770 | 1,362 | 15 | 152,540 | 1,784 |
| Larger middle | L1 | 5,373,952 | 1,362 | 3,269 | 1,362 | 1,307 | 16 | 195,130 | 1,370 |
| Larger middle | L2 | 2,752,512 | 101 | 253 | 126 | 101 | 18 | 150,556 | 144 |
| Larger middle | L2 | 2,752,512 | 101 | 253 | 101 | 98 | 19 | 171,675 | 112 |

## Stop at the h-th mark

Order the B sites by index. Group qualifying labels by the position
j of their h-th mark in this order. A violation gives N = 2²⁸ labels
in one group, h ≤ j ≤ B. In the first j sites P each such label has
exactly h marks and therefore w = m−h marks outside P. In particular
excess marks later in the original region are available for outside
comparisons. No later sites have to be described as part of the region.

For t distinct sampled labels specify P, the h-subset marked there by
each sample member, and pairs of labels agreeing at s distinct sites
outside P. Condition on the locations in P. Project to scalars preserving
distinctness and subtract the first polynomial from all polynomials and
from the table. The first h marked table values are now zero. This
leaves j−h unknown table values. Each other polynomial is its interpolant
through the specified h points plus its monic root product on those
points times an arbitrary polynomial of degree below k−h. Patterns with
coincident points within a required interpolation set are discarded.
The number of scalar parameters is thus at most

    K = B−h+(t−1)(k−h) = B−k+t(k−h).

In particular for h=k the cost of the unknown table is independent of
the sample size. All outside constraints are homogeneous and linear
in the parameters. Each tested location is algebraic over them on the
open set where the polynomials are distinct. As in RadiusRegion, the
weighted slice count of [RadiusDimension](RadiusDimension.md) bounds
the conditional probability for the fixed pattern by

    (K+1) (q/W)^K ((k+W)/q)^s,    W = floor(k/3).

The bound is uniform over the exposed locations. The conditioning is on
a fixed description before summing over all descriptions.

## Testing different sample sizes on one group

Use binary logs. Choose j uniformly in [h,B], then P and its h-subsets
uniformly at their specified sizes. An upper bound for this charge is

    log(B−h+1) + B log(2.72 n/B) + t log C(B,h),

where C denotes the binomial coefficient. At each outside site give
weight 1 to an empty mask and z/C(t,2) to each specified pair, with
z = ftw/(1000n) from the trial. Charge n log(1+z) for normalization.
For each trial sum the prior weights of realized descriptions divided
by their probability bounds. This random variable has mean at most one.

At occupancy c ≥ 2 all C(c,2) pair choices are available. Each such
site contributes to the log of the sum at least

    log(q z / ((k+W) C(t,2))) + log C(c,2).

Other sites contribute zero. Subtract the charges above and the
additional K log(q/W) + log(K+1). For independent uniform sampling
with replacement, repair each duplicate by an unused label from
the same group and discard the duplicate's outside marks. The
inside description charge still applies. The reward is between
0 and 64 bits per site, so the expected deduction is at most
64w C(t,2)/N. The scoring patterns can omit outside hits.

Let G(y) be the mean site reward for binomial occupancy with
parameters t,y. The checker truncates the increasing multiplicity
term at c=17. Give positive outside frequencies mass y/w. The
expected total site reward is the mean of w G(y)/y. Subtract all
charges, the rounded repeat deduction and 281 bits, then divide by
tw. Take the positive weighted sum of these quantities over trials
and add the nonnegative multiplier times w/(ny)−1. This adjustment
has nonpositive mean. The strictly positive pointwise margins in
the table force some trial to have a distinct sample with log score
above 280. Markov's inequality and a union over all 185 trials cost
at most 185 · 2⁻²⁸⁰ < 2⁻²⁷².

Run `python radius_dense.py` with assertions enabled. In
`radius_dense.json` each row contains n,k,m,B,h, the multiplier and
triples (weight,t,f). Weights and multiplier use units of 10⁻⁷.
The checker bounds the successive binomial masses from above starting
at zero hits, rounding each recurrence upward. It subtracts these
from one to bound the tails from below. It uses the left endpoint
for the increasing reward and the right endpoint for denominators,
including on the first interval adjacent to zero.

## From exceptional labels to all lists

In any set of d ≥ B sites, choose a uniform B-subset. Each label
with at least h marks in the larger set qualifies in the smaller
one with probability at least C(B,h)/C(d,h) by tracking any fixed
h marks. Thus fewer than

    E = (B−h+1) N C(d,h)/C(B,h)

labels have h or more marks in the larger set. For the cap L of
2⁷⁷ on L0 and L1 or 2⁷⁶ on L2, the checker verifies
2(d−h+1)E ≤ L by integer products. Above the cap, averaging at
most d marks for those exceptional labels and h−1 for all others
gives the last-column claim.

For h=k the fractional prefix length of [RadiusBlend](RadiusBlend.md)
on the entire list is consequently at least kd/(k−1/2). Indeed the
first d sites in frequency order have mass at most k−1/2, and all
later frequencies are at most (k−1/2)/d. This does not impose the
same bound on smaller sublists without adjusting their size in the
calculation. Lists whose marks avoid such dense regions remain open.
