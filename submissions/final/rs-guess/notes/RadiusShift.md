# A larger prefix and a correction for late hits

This improves the unconditional marked-list bounds of
[RadiusBlend](RadiusBlend.md). For each row draw n independent uniform
points from a set of 2⁶⁴ distinct field elements. Except with probability
below 2⁻²⁶⁹ across the three rows together, every list of
distinct polynomial tuples of degree below k with m chosen matches
each to the same table and distinct locations on the marked support
has size at most 2⁷⁷ on L0 and L1 or 2⁷⁶ on L2.
The choices of marks, table and list may depend on the draws. There is
no hypothesis on overlaps, frequencies, or concentration in a region.

| Layer | n | k | Previous m | New m | First draw reduction needs |
|---|---:|---:|---:|---:|---:|
| L0 | 15,204,352 | 24,838 | 105,000 | 100,000 | 78,859 |
| L1 | 3,801,088 | 1,556 | 7,690 | 7,300 | 4,622 |
| L2 | 2,752,512 | 101 | 670 | 636 | 256 |

The marked error fractions 1−m/n increase by 5,000/15,204,352,
390/3,801,088 and 34/2,752,512. Duplicate draws still require their own allowance.

## Choosing the prefix

Use the prefix and trimmed trials of RadiusBlend with the parameters
below. Write a=k/m, b=ρk and A=b/m. For each nonempty sublist take
the least fractional width of a set of sites covering **b** marks on
average. This means taking sites in decreasing frequency order, splitting
at most the last one. For L0 and L1 choose a sublist maximizing its size divided by the
u-th power of this width. Since every width lies between b and nb/m,
the sublist has at least 2⁷⁷(m/n)^u ≥ N labels. As usual one may start
with any finite offending list.

| Layer | ρ | u | N | ε | λ | β |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 1.070 | 8 | 529,133 | .0491 | .0844 | 1.075 |
| L1 | 1.075 | 6 | 7,582,269 | .0670 | .1035 | .948 |

Let c count fractional prefix marks of a random label. We use both

    E |c−b| ≤ 2 ε b,       E (c−k)₊ ≤ λ k.

Indeed on any positive fraction r of the labels with mean prefix
count z ≥ b, the same prefix scaled by b/z suffices. Maximality
gives r ≤ (b/z)^u. Apply this to the labels above b for the first
bound, using E c=b. Apply it to the labels above k for the second
(their mean is at least b). Maximizing (z−h)(b/z)^u over z ≥ h
gives h(b/h)^u (u−1)^(u−1)/u^u at h=b and h=k respectively.
For prefix trials rounding the last site preserves expected positive
excess at the integer breakpoint k. Use λ in the ordered star charge.
The first inequality is used with the fractional prefix throughout.

## Adapting the width penalty on L2

Set ρ = 1.070 and β = .740. For a sublist of fractional width bx,
use its size divided by the following function as the quantity to
maximize over all nonempty sublists.

    Φ(x) = min(x⁵, 640 x⁴, 640 · 1600 x³).

As in RadiusBlend this lets us use a larger exponent where concentration
matters most and a smaller exponent on wide regions. Moving both
transition points to the right keeps exponent 5 through width 640b.
We can afford the resulting loss in sublist size by treating the
narrowest regions separately.

| x interval | u | N | ε | λ | Bands | Trials |
|---|---:|---:|---:|---:|---:|---:|
| [1,3] | 5 | 2¹⁹ | .0820 | .1149 | 6 | 36 |
| [3,6] | 5 | 2²⁷ | .0820 | .1149 | 7 | 32 |
| [6,640] | 5 | 2³² | .0820 | .1149 | 60 | 409 |
| [640,1600] | 4 | 2³⁶ | .1055 | .1383 | 5 | 21 |
| [1600,5000] | 3 | 2³⁶ | .1482 | .1815 | 2 | 7 |

Since 1 ≤ x ≤ n/m, comparison with the entire list gives at least
2⁷⁶ Φ(left)/Φ(n/m) ≥ N labels in each case, where left is the
lower endpoint of the interval containing the maximizing x. For
x' ≤ x we have Φ(x')/Φ(x) ≤ (x'/x)^u by using the monomial attaining
the minimum at x. This gives the two excess bounds above, including
when scaling a prefix crosses an interval boundary.

The frequency cutoff for the prefix is at most 1/x by averaging.
For an upper endpoint C we also know E_*[P/y] = bx/m ≤ AC, since
the prefix contains only sites of positive frequency y. Thus each
band can add a nonnegative multiple of P/y−AC to the score. This
uses the larger prefix mass A in both the adjustment and the
combination of the two minima.

## Correcting the second moment

Sample labels independently from this sublist. With i predecessors,
let L count marks of the current label hit by at least two predecessors.
At a site of frequency y set v = Pr[Bin(i,y) ≥ 2]. Write E_* for
expectation over a uniformly chosen mark of a uniformly chosen label.
Split the mass of each site by its fractional prefix membership, and
let P be the resulting zero-one indicator. Thus E_* P = A and
E[P | current label] = c/m.

For each i choose a nonnegative offset w and a positive tangent
parameter d. A lower bound for E min(L,k)/m is the E_* average of

    (v+a)/2 − ε A w − d/4
      − ((v−a−w(P−A))² + a v(1−v) + n/(4mN))/(4d).           (1)

To see this, subtract w(c/m−A) from L/m−a. Restoring this term
in the expected absolute value costs at most 2εAw. Conditional on the
current label, the mean of the corrected variable is the conditional
mean of v−a−w(P−A). Jensen bounds the squared mean by the conditional
mean of its square. The correction is constant given the label and
therefore leaves the conditional variance unchanged.

For that variance use [RadiusTrim](RadiusTrim.md). The overlap of distinct
labels is at most k by polynomial root counting. The variance bound there
before the last relaxation, divided by m², is at most

    a E_* v(1−v) + sum_j v_j(1−v_j)/(mN).

Each summand in the numerator is at most 1/4. This gives the last
two terms in the numerator of (1). Apply |x| ≤ d/2 + x²/(2d)
to the corrected variable and use min(x,a) = (x+a−|x−a|)/2.
This proves (1).

The reason for the offset is that late hits tend to be much more
common inside the prefix. The prefix mark count is close to b in
mean absolute deviation, so subtracting the predictable difference
between the two groups can substantially reduce the squared term.
The offset is used only in the proof. It need not be transmitted.

## Directed check

Run `python radius_blend.py i --shift` with assertions enabled for
i = 0, 1, 2. The data files are `radius_shift.json`, `radius_shift1.json`
and `radius_shift2.json`.
Compared with RadiusBlend each trimmed trial appends a vector of
offsets w, in units of 10⁻⁸ like d. The checker expands (1) separately
for P=0 and P=1 as a quadratic in v. Its leading coefficient is
−(1−a)/(4d), so endpoint evaluations suffice. It rounds the polynomial
coefficients down and uses nonnegative v in Horner evaluation. The
inside and outside minima are combined in proportions A and 1−A.

All other charges, including the repeat corrections, the priors
and the 280-bit threshold, are those of RadiusBlend. The sublist
and prefix are common to every trial in the applicable band. A
positive weighted score therefore gives a distinct sample passing
the threshold in some trial. There are 50 bands and 205 trials
on L0, 70 bands and 352 trials on L1, and 80 bands and 505 trials
on L2. The union costs at most 1,062 · 2⁻²⁸⁰ < 2⁻²⁶⁹.

## Selector estimate

Run `python radius_holdout.py --shift`. Keep the original packing,
draw counts, 20 extra positions per layer, and 1600/295 accounting.
The ticket limits are 26,824,908,135,812, 19,280,125,345,947 and
20,220,100,733,373. Each row below uses 50,000 holdout samples.

| Seed | Baseline mean bytes | Shifted mean bytes | Shifted mean mandatory trials | Shifted mean total trials | Shifted p99 total trials |
|---|---:|---:|---:|---:|---:|
| 769071 | 35,988.57 | 35,637.78 | 3.036 M | 23.221 M | 28.305 M |
| 2950122 | 35,988.40 | 35,636.62 | 3.039 M | 23.214 M | 28.305 M |

The combined mean is 35,637.20 bytes. This saves about 351 bytes
against the original baseline and 150 against RadiusBlend. Keeping
L2 at 670 with only L0 and L1 shifted gave 35,673.76 bytes on the
same seeds. The mean remains 2,869 bytes above 32 KiB. These are
selector estimates. No timings, formal certificate or change to the
executable follows from the paper argument.

## Distance to the first draw reduction

The last column of the opening table keeps each layer's original
ticket threshold. A more optimistic screen allows the changed layer
to consume every trial left after paying for the other mandatory
searches at the shifted thresholds. Use the selector's 26 windows
of 2²⁰ trials as a reference workload. For layer i subtract the sum
of 2⁶⁴/t over all other thresholds t from that workload, giving R.
Require a ticket of at least ceil(2⁶⁴/R). Binary search the agreement
threshold with one fewer draw, keeping the draw error allocation and
20 extra positions fixed.

| Layer | Draws tested | Largest m at this workload | Mean trials for this ticket alone at the new paper m |
|---|---:|---:|---:|
| L0 | 14 | 90,260 | 104.53 M |
| L1 | 11 | 5,561 | 496.83 M |
| L2 | 8 | 329 | 3,827.91 M |

The calculation uses exact fractions in `draw_screen`. Each row
changes only one layer and spends the same available workload, so
the three relaxed targets cannot be combined. Even the closest
case still needs 9,740 fewer marks. The screen omits optional
selection work and does not predict wall time or guarantee a
smaller transcript after changing the draw count.
