# A larger decoding radius at the same list cap

Take n = 12,582,912 independent uniform draws from the field of size
Q = 2⁶⁴. Use k = 24,838 and m = 66,000. For each distinct tuple of
polynomials of degree below k, mark m agreements with a common table.
Require distinct evaluation points on the union of the marks. All
choices can depend on the draws. Except with probability at most
**4,074 · 2⁻²⁸⁰**, every such list has at most **2⁷⁷** tuples.
This gives a marked error radius of **99.47548%**. This tolerates 1,322
more errors than [RadiusSlots](RadiusSlots.md). The separate protocol
allowance of 20 repeated positions stays unchanged.

## Give the two branches different rates

Keep the first-pair distribution, exposure order and slot score of
[RadiusSlots](RadiusSlots.md). In a slot with M eligible sites, L late
hits and baseline Bernoulli rate r, let x = −ln(1−r) and let
R = log₂(r/(1−r)). The ordinary branch keeps rate r. Fix a shortening
row (g,j,b) of [RadiusLift](RadiusLift.md). When L ≥ k+g use the
rank and shortening experiments of [RadiusClosure](RadiusClosure.md),
with counts k and k−j respectively. Use the same θ as RadiusSlots.
Put H = k−θj and use the following Bernoulli rate for count c.

    r(c) = 1 − exp(−xc/H)

All these choices depend only on trial parameters. Give the
ordinary branch probability 1/4 and each of the 23 pairs of branches
probability 1/64 per branch. Abort on unused mass. Including the
factor 1/2 for avoiding accidental matches costs at most eight bits.
The second mask in the rank experiment retains rate 2⁻¹⁵.

Let D take values k and k−j with probabilities 1−θ and θ. This law
combines lower bounds on log mass, since the maximum dominates the
average. The contribution from zero factors is exactly unchanged,

    E M ln(1−r(D)) = −Mx.

The gain in the log odds terms, measured in bits, is at least

    G = E D log₂(D/H) ≥ 0.

Indeed f(u) = ln((exp(u)−1)/u) is increasing and convex, by writing
the ratio as the integral of exp(tu) over 0 ≤ t ≤ 1 and applying
Hölder. The new natural log odds are ln x + ln(D/H) + f(xD/H).
Under the probability law weighted by D/H, the mean of xD/H is
x E D²/H² ≥ x. Jensen therefore gives E[D f(xD/H)] ≥ H f(x).
The remaining gain G is nonnegative by convexity of u ln u.

The rank term still cancels up to favorable rounding of θ. After
subtracting kR the improved bound in bits is

    (1−θ)(log₂ binom(L,k) − 555)
      + θ(log₂ binom(L,k−j) − jR − b) + G.

Use this only where the row applies. For the chord test, extend
the displayed expression analytically to k and require its value
there to be nonnegative even without G. Concavity then gives a
lower bound proportional to L−k up to the tested right endpoint.
Take the best applicable row or ordinary branch for each interval
and the minimum resulting slope across intervals. Rounding G down
and capping this slope from above preserve the lower bound. No
implementation of irrational Bernoulli rates is required.

## Make the repeat cost depend on the mark frequencies

Use the entropy maximizer, site average E and label averages E_U of
[RadiusTilt](RadiusTilt.md), with η = 1/10, a = k/m and p = m/n.
The endpoint argument there with N₀ = 41,000 bounds every atom
by 1/N₀ and E_U y by .377. Write z = y exp(3(.377−y)).
The [three small trials](../radius_split.json) exclude E z ≥ .28
outside probability 3 · 2⁻²⁸⁰. They use the original binomial chord
and the repeat bound 1/N₀. The tenth-power minorants use upper
bounds 3.77 and 6.24 on 10a and 10(1−a).

By entropy contraction the probability δ of an identical pair is

    δ ≤ 2⁻⁷⁷ (E z / p)¹⁰ ≤ (E z / .28)¹⁰ / 800,000
      ≤ E z / (.28 · 800,000).

In particular E y ≤ (k−1)/m + δ < a by root counting. The final
linear bound lets the interval calculation charge repeats to the
same site law used for scoring the trial.

Use pair prices a_i, late prices β_i and clipping prices c_i,c_A
as in RadiusSlots. Let h and l be the largest and smallest a_i
over slots. Deleting a mark that eliminates a pair costs at most h
in pair price and eliminates no late hit. If it moves the pair,
the cost is at most h−l and the old third hit ceases to be late.
Deleting a later hit directly loses only its late price before
clipping. In each case at most one unit of each clipped count
is lost across all slots. Thus an upper bound per deletion is

    C = max(0, h, h−l + max_i β_i) + max_i c_i + c_A.

Replace repeats by unused labels with no marks as in RadiusSlots.
Subtract C m binom(t,2) z / (.28 · 800,000) pointwise from the
trial score. Its expectation covers every deletion. The other
centered corrections, normalization, bands and cuts are unchanged.

## Checking the finite inequalities

Run `python radius_slots.py --split` with assertions enabled, NumPy
and GCC. The [driver](../radius_slots.py) checks the auxiliary chain,
the three small trials and [all bands](../radius_split.jsonl.gz).
The [kernel](../radius_slots.cpp) uses the left endpoint for the
exponential in z and the right for the factor y. It bounds exp(u)
above by (1−u/2³⁰)^(−2³⁰), rounding up at scale 10¹⁶ after the
initial reciprocal and each squaring. All score tests use integer
bounds. The encoding is the same as in RadiusSlots.

The 23 bands cover 612 leaves with 3,087 main trials. The strict
pointwise tests give the same contradiction as RadiusSlots after
averaging over the site law. Adding 984 auxiliary trials and three
repeat trials gives 4,074. Combined with [L1](RadiusStride.md) and
[L2](RadiusTop.md), the total is 46,776 trials, below 2¹⁶.

## Effect on the selector

Run `python radius_move.py --split --extra`. At 14/11/9 draws with
66,000 / 6,200 / 530 marks, the L0 ticket increases to 4,185,931,360,914.
The minimum widths stay 229/232/233 and commitment work stays at
71,827,453 permutations. Mandatory exhaustion is below 4.02 · 10⁻³⁴.
The mandatory tail at 28,300,000 trials is at most .002298732.
With optional windows limited as in RadiusSlots at 22/23/25, the
combined tail is at most .005310677 in the independent geometric model.

| Seed | Mean bytes | Mean trials | p99 trials rounded up |
|---:|---:|---:|---:|
| 571019 | 34,363.50 | 23,252,406 | 27,248,640 |
| 820173 | 34,363.42 | 23,257,041 | 27,249,534 |

Each holdout has 200,000 samples. The mean is 1,595.46 bytes above
32 KiB and no sample fell below it. The main gain is more room
for reducing another layer's draw count. With the other layers
fixed, the mandatory tail screen for eight L2 draws now permits
229 marks, up from 172. The current L2 bound is still 530. This
model does not measure verifier time or secure-step time.
