# Counting interpolation sets in a common prefix

Use the random evaluation model of [RadiusShift](RadiusShift.md).
Draw n points independently and uniformly from Q = 2⁶⁴ distinct
field elements. Each label is a distinct tuple of polynomials of
degree below k, with m marked matches to a common table. Require
distinct evaluation locations on the union of marks. Labels, table
and marks may all depend on the draws. We keep the 2⁷⁷ list cap.

| Layer | n | k | Old m | New m | ρ | u | N | ε | λ | β |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| L0 | 15,204,352 | 24,838 | 100,000 | 97,000 | 1.143 | 8 | 414,704 | .0491 | .1431 | 1.102 |
| L1 | 3,801,088 | 1,556 | 7,300 | 7,100 | 1.200 | 6 | 6,418,183 | .0670 | .2001 | .969 |

## Every label can interpolate

Start with any finite list above the cap. Put b = ρk. As in
RadiusShift, choose a nonempty sublist maximizing its size divided
by wᵘ, where w is the least fractional width covering b marks on
average. Take sites in descending order of frequency y, splitting
at most the last one. Since b ≤ w ≤ nb/m the retained size exceeds
2⁷⁷(m/n)ᵘ ≥ N. Write c for the fractional prefix count of a uniform
retained label, so E c = b.

For a fraction r of labels with mean z in this prefix,

    r z ≤ b r^(1−1/u).

When z ≥ b, scaling the prefix by b/z gives the claim by maximality.
For z < b it follows directly. Apply this inequality to the complement
of a single label. Since r^(1−1/u) ≤ 1 − (1−1/u)(1−r), the omitted
label has c ≥ (1−1/u)b ≥ k. The choice of ρ makes this last step
possible.

Round the split site into the prefix with probability equal to its
fraction. Every resulting count C is at least k, since even rounding
down leaves floor(c) marks. Rounding preserves the expectation of
positive excess at every integer h, by linearity between integers.
Applying the same subset inequality to the labels with c > h gives

    E (C−h)₊ ≤ max_{r≥0} [b r^(1−1/u) − h r]
              = bᵘ (u−1)^(u−1) / (uᵘ h^(u−1)) = D(h).

Thus E (C−k)₊ ≤ λk. The centered fractional bound E |c−b| ≤ 2εb
follows by the same calculation at b before rounding. This retains
both families of trials from RadiusShift.

## Counting all choices of k marks

All logarithms are base two. For R(h) = log(h/(h−k)), telescope
the successive increments of log binom(C,k) to get

    R(m)(C−k) + Σ_{h=k+1}^{m−1} (R(h)−R(h+1))(min(C,h)−k).

Every coefficient is positive. Taking expectations gives a lower
bound B by replacing C−k with b−k and min(C,h)−k with b−D(h)−k.
The integer checker rounds each term down. On L0 this still gives
more than 0.534 bits per degree per label, and on L1 it gives more
than 0.655. This gain counts distinct
descriptions that a single realization satisfies simultaneously.

## Interpolation trial

Fix t abstract slots and a j-site prefix P. Specify k sites in P
for each slot and one pair of slots at each of s selected outside
sites. Require table matches at the specified inside sites and
agreement of each outside pair. Condition on the locations in P.
By [RadiusDense](RadiusDense.md), the conditional probability of
realizing a fixed description with distinct labels is bounded by

    (n+1) (Q/W)^(j−k) ((k+W)/Q)^s.

Here W is any integer with 2 ≤ W < Q−k. Indeed a scalar projection
over the algebraic closure separates the tuples while preserving
equalities. Subtract the first polynomial from every polynomial
and the table. The first k specified values are zero, leaving j−k
free table parameters. Each polynomial interpolates linearly from
these parameters. Discard descriptions with repeated locations
within a required interpolation set. On the separating open set
each outside equation is nonzero in its own location.

For clarity, group feasible outside grids by linear rank r ≤ j−k
in the parameters. A generic affine r-dimensional slice meets each
of these finitely many kernels at a single separating point. The
substitution in [RadiusDimension](RadiusDimension.md) gives Wʳ
isolated lifts per grid, and the s equations have degree at most
k+W. Components through these lifts have dimension at most r since
each outside location is algebraic over the slice variables. The
degree sum is at most (k+W)^s. The isolated grid bound therefore
gives at most Qʳ(k+W)^s/Wʳ grids at this rank. Sum over ranks and
divide by Q^s. The bound is uniform in the conditioned locations.

Choose descriptions before the draws, independently at each site.
With probability g put the site inside and mark each slot there
independently with probability q. Otherwise give the empty choice
weight 1 and each pair weight z/binom(t,2), normalizing by 1+z.
Discard invalid sizes without renormalizing. Sum the prior masses of
realized descriptions divided individually by their probability
bounds. This nonnegative random variable has expectation at most 1.

For t distinct sampled labels and a rounded prefix, use every choice
of k inside marks per slot. At each outside site hit by d ≥ 2 slots
use every pair among them, leaving all other outside sites empty.
The log of the resulting contribution is at least

    n log((1−g)/(1+z)) + tk log(q/(1−q)) + k log(Q/W) − log(n+1)
    + j I + Σ_slots log binom(C,k) + Σ_outside F(d),

    I = log(g(1+z)/(1−g)) + t log(1−q) − log(Q/W),
    F(d) = log(Q z / ((k+W) binom(t,2))) + log binom(d,2)   for d ≥ 2,
    F(0) = F(1) = 0.

Sample independently with replacement first. Replace each repeated
identity after its first occurrence by an unused label, using its
inside marks and ignoring its outside marks. The checker ensures
t ≤ N and 0 ≤ F ≤ 64. Each replacement loses at most 64m outside
bits and m inside bits since binom(C,k) ≤ 2^m. Deduct at most
65m binom(t,2)/N in expectation.

## Combining the trials

Average the lower bound over sampling and rounding. The slot sum
contributes at least tB. In the marked-site distribution of
RadiusShift, a site of frequency y has mass y/m. Split that mass by
the fractional membership of the site in the prefix. The remaining
site terms are m times the mean of I/y inside and E F(Bin(t,y))/y
outside. The prefix contains only positive-frequency sites, and
zero-frequency sites outside contribute nothing. For an interval of
y use the lower endpoint in the numerator of the outside reward by
monotonicity, truncating the binomial bonus at 17 hits. Divide by the
upper endpoint. For the negative lower bound on I divide by the
positive lower endpoint. Bands touching zero omit this trial type.

In the JSON files an interpolation row has entries
[weight, "i", t, W, 10⁸g, 10⁸q, 100z]. The prefix and trimmed rows
use the unchanged RadiusShift conventions. Within each cutoff band
subtract 280 bits per trial, divide by (t−1)k, and take the indicated
nonnegative combination. Adding a nonnegative multiple of m/(ny)−1
cannot increase the mean since the support has at most n sites.
The checker bounds the combination separately inside and outside
and combines the minima with weights b/m and 1−b/m. Strict
positivity forces at least one trial to exceed 280 bits in expected
log contribution, hence some realization of the sampling choices
does too. Markov's inequality for that trial and a union bound over
all bands suffice. No sampling choices enter the failure budget.

## Reproduction and size estimate

Run with Python assertions enabled in this directory.

    python radius_blend.py 0 --basis
    python radius_blend.py 1 --basis
    python radius_blend.py 2 --shift
    python radius_holdout.py --basis

L0 uses 50 bands and 189 trials, L1 uses 34 bands and 144 trials.
Retaining the 505 L2 trials from RadiusShift gives a total failure
bound 838 · 2⁻²⁸⁰ < 2⁻²⁷⁰ for these marked lists. L2 stays at 636
marks and a 2⁷⁶ list cap. The protocol needs its separate duplicate
allowance.

The selector simulation keeps the domains, draws and 20 extra
positions fixed. Each seed uses 50,000 samples.

| Seed | Baseline bytes | New bytes | Mean mandatory trials | Mean total trials |
|---|---:|---:|---:|---:|
| 769071 | 35,988.57 | 35,585.32 | 2.512 M | 23.122 M |
| 2950122 | 35,988.40 | 35,584.58 | 2.515 M | 23.116 M |

The mean is 35,584.95 bytes, about 52 bytes below RadiusShift and
2,817 bytes above 32 KiB. Using the optimistic 26-window screen
of RadiusShift, dropping one draw needs at most 90,330 marks on L0,
5,566 on L1 or 330 on L2, each tested separately. The respective
thresholds at the original ticket prices remain 78,859, 4,622 and
256. Trial counts alone cannot establish secure-step time. These
are paper results with no executable or Lean changes.
