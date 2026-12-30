# Clipping at two predecessor counts in one list trial

Take the [RadiusSecant](RadiusSecant.md) L0 model with n = 12,582,912,
k = 24,838 and **m = 63,000**. Draw independent uniform elements of the
base field of size 2⁶⁴. Use distinct locations on the union of marks.
The common table, the distinct polynomial tuples of degree below k
and their chosen marks can follow the draws.

Outside probability **2,613 · 2⁻²⁸⁰**, every list above 2⁷⁷ has the
following restriction at every entropy maximizer with η = 1/10.
Write y for the site marking probability and give sites mass y/m.
Let H be the mass with .012999 ≤ y ≤ .013001 and C the mass with
.001099 ≤ y ≤ .001101. Then

    9H + 4C < 8.384.

For example, H = .88 requires C < .116, and H alone must be below
8.384/9. There is no restriction on the remaining frequencies or on
the number of marks per label in either interval. This is a conditional
exclusion at 500 fewer marks than RadiusSecant. The unrestricted
bound stays at 63,500 marks.

## A joint estimate that averages over histories

Use the law w maximizing E_* ln y + η H_entropy(w), as in
[RadiusMoments](RadiusMoments.md). Let E_* denote expectation under
the site masses above. Sample iid labels. For i < j use a common
sequence of j predecessors and one additional independent label U.
Take the sets of sites hit at least twice in the first i and first
j predecessors. We can also use one hit in both definitions. In
this estimate intersect both sets with the two frequency intervals.
This only decreases the counts. Let X ≤ Y be their fractions on U.
The two marginal expectations equal those for the respective slot
counts after this restriction, since the current label in either
slot is independent of its predecessors. The coupling is used only
to bound a sum of expectations.

Write u,v for the site probabilities of the two events, including
the restriction. Thus u,v are binomial tails at i,j on the retained
sites and zero elsewhere. Put s = E_* u, t = E_* v, a = k/m,
Z = X+Y−2a and D = Y−X. Define

    V₊ = η E_* [(3u+v−(u+v)²) y/(1−y)],
    V₋ = η E_* [(v−u)(1−v+u) y/(1−y)].

Take the integrands to be zero on omitted sites. V₊ and V₋ bound
the variances over histories of the conditional means of X+Y and D.
Indeed, the sum of the two site indicators has second moment 3u+v
by nesting. Their difference is an indicator of probability v−u.
Apply the [spectral expansion](RadiusSpectral.md) to each function
of the j row bits, allowing a function to ignore the last j−i bits.
For each nonempty subset of rows the correlation matrix of products
is the corresponding entrywise power of the one-row correlation
matrix. The same diagonal bound applies to each power by the Schur
product theorem. Summing squared expansion coefficients replaces
the indicator variance in RadiusSpectral by the indicated variance
of the sum or difference.

Given the history, the spectral bound on variation across current
labels applies to the sum of the two fixed indicators. Its conditional
site variance is three times the first set's mass plus the second
set's mass minus the squared sum of the masses. Total variance gives

    E Z² ≤ (s+t−2a)² + η [3s+t−(s+t)²] + (1−η)V₊.

Take b = .157. Given conditional mean x for D, it is the fraction
of U in a fixed site set. The two-tangent estimate gives

    E[(D−b)₊ | history] ≤ .000120032 + .039x + 2.5x².

This holds for the whole interval [0,1]. For each cell of length
10⁻⁴ use its upper endpoint minus the lower bound on E min(D,b)
from [radius_secant.py](../radius_secant.py), then subtract .039x + 2.5x²
at the lower endpoint. The largest remainder is at most .000120032.
The checker uses the computed remainder c rounded up at scale 10¹⁰.

As in [RadiusSecantLimit](RadiusSecantLimit.md),

    |X−a| + |Y−a| ≤ b + Z²/(4b) + (D−b)₊.

Hence a lower bound for E[min(X,a)+min(Y,a)] is

    (s+t+2a − b − (upper bound on E Z²)/(4b)
       − c − .039(t−s) − 2.5[(t−s)²+V₋])/2.

This uses both random conditional masses. Replacing them by their
means inside the conditional clipping formulas would lose the two
variance terms.

## A 384-slot application

Suppose 9H + 4C ≥ 8.384. Since H+C ≤ 1 this forces H ≥ .8768
and H+C ≥ 8.384/9 > .93. By entropy contraction with power ten
and stationarity, the repeat probability is at most
2⁻⁷⁷(E_* y · n/m)¹⁰. Use the untilted calculation in
[RadiusTilt](RadiusTilt.md), which only needs stationarity on the
positive support and comparison with uniform labels. Here E_* y
is below .013001 + .07, so the repeat probability is below 2⁻³⁴.

Use [RadiusSlots](RadiusSlots.md) with W = 8,192, late probability
.006, no intercept loss, and the 45 auxiliary rows and branch rates
of [RadiusLadder](RadiusLadder.md). For each i from 1 through 383
give each particular first pair ending at slot i+1 probability

    qᵢ = (m/n) [.876 · .013 · .987^(i−1) + .124 · .0011 · .9989^(i−1)]

rounded down to units of 10⁻¹⁵, with a minimum of one unit. All pair,
late and clipping prices are positive. Omit sites outside the two
intervals in the lower estimates for those terms, keeping the full
empty-site and rank charges. The expected second-hit count divided
by m is bounded below by the retained site average of i y(1−y)^(i−1).
Debit 160 m binom(384,2) / 2³⁴ for repeats and reserve 280 bits.

For the first-hit clip A pair i with i+6 for 36 ≤ i ≤ 41. For the
late clip B pair i with i+10 for 102 ≤ i ≤ 111. These are disjoint
within each price and the two prices are constant over the slots.
Use the joint bound on those pairs. All unpaired slots use the
chord aμ or a conditional quadratic minorant from RadiusSecant
averaged using μ²+η E_*[u(1−u)y/(1−y)] as the upper second moment
of the conditional mass, where μ = E_* u.

## Checking the region

Run `python radius_bridge.py` with assertions enabled and NumPy.
The [checker](../radius_bridge.py) splits the allowed H range into
ten intervals. In each, take the upper edge C = 1−H and the lower
edge C = max(0,(8.384−9H)/4). The kink at 8.384/9 is moved slightly
left to .931555 with C = 0 there. This enlarges the tested polygon.

Within each frequency interval, bracket u,v by monotonicity and
bound all nonnegative products outwards. Before rounding, those
upper and lower inputs are linear in H,C. Each fixed single-slot
quadratic lower estimate is concave in the masses. The paired
estimate also has only negative squares of affine forms after
the upper and lower endpoints are substituted. Each cell uses
one common choice of minorants at all four vertices, so it suffices
to check those vertices with outward rounding. This argument
does not require a maximum of quadratics to be concave.

The auxiliary exceptions use 984 + 1,628 trials. One additional
trial suffices for all vertices since its prior, rates and rank
parameters stay fixed. Only the expectation estimates change.

The smallest certified margin after reserving 280 bits is **9,437
bits**, rounded down. It occurs at H = .8768, C = .1232. Using the
same single-slot choices in place of all 16 paired estimates gives
−11,942 bits there. These margins measure the strength of the
list-counting argument. The transmitted proof size is unchanged.
