# A seven-dimensional test at 67,322 agreements

Use the [RadiusLift](RadiusLift.md) L0 model. Draw 12,582,912
independent uniform elements of the field of size 2⁶⁴, using distinct
locations on the union of the marks. Each distinct polynomial tuple
of degree below 24,838 marks 67,322 matches with the same table.
The choices can follow the draws.

Suppose there are more than 2⁷⁷ tuples. For **any** maximizer of the
[entropy objective](RadiusMoments.md) with η = .116, give each site
of marking probability y mass y/67,322. Let ν denote the resulting
distribution of y. Use the reference distribution ν₀ below.

| y | Reference mass |
|---:|---:|
| .000955 | .135 |
| .003500 | .030 |
| .004900 | .035 |
| .028000 | .800 |

Except with probability at most 993 · 2⁻²⁸⁰, every such list satisfies

    sup_z |ν([z,1]) − ν₀([z,1])| > .044.

It also satisfies the projection inequality (3) below. This gives
a test on seven averages without bounds on individual frequencies.
The reference distribution approximates a difficult case found by
numerically minimizing the best of several trial scores. The proof
uses only the displayed numbers. The search did not establish that
this case is worst, and the test leaves other distributions open.

## A second consequence for spread-out distributions

Start with ν₀. Move each unit of mass by at most 5% of its initial
frequency, allowing arbitrary splitting. Then move up to .002 total
mass anywhere. The resulting law is also excluded. The first step
alone could change the cumulative distribution by .800.

To see this, each observable below is a binomial tail for at least
one or two hits multiplied by a frequency cutoff. None of the four
5% intervals crosses a cutoff (0, .0024, .0033, .004, .0055, .007).
On each interval the derivative of the tail with respect to ln y is
the threshold times the probability of exactly that many hits. For
one hit this is at most 1/2 for i ≥ 2 trials by maximizing at 1/i,
and at most .03 for i = 1. For two hits and i ≤ 9 use
2 binom(9,2) · .03². For i ≥ 10 the sum of the probabilities at
one and three divided by the probability at two is at least
2√(2(i−2)/(3(i−1))) > 1.5 by AM-GM. Thus the derivative is at most
.8. Each average changes by at most .8 ln(20/19) + .002 < .044,
which suffices by (2). The bound on the log also follows by
integrating 1/(1−x) ≤ 1 + x/.95 on [0,.05].

## Pool the quadratic losses across trials

Use the nine trials in [radius_projection.json](../radius_projection.json).
The first 984 auxiliary trials from RadiusLift are shared. Write
m = 67,322, k = 24,838, n = 12,582,912 and N = 2²³. The endpoint
checks ensure atom mass below 1/N as in [RadiusZones](RadiusZones.md).

The certificate starts with two multipliers followed by trial rows.
Each row stores a weight, parameters [cut,t,W,q,j,f,r] and two
arrays of zero-based quadratic indices for B and A. Weights and
multipliers are in billionths, cutoffs in millionths and the four
probabilities in hundred-millionths. In the RadiusZones experiment,
use q for the frequent description, j for the uniform pair, and
1−q−j for empty. Use f until the second hit and r for late hits.
Treat all sites with y at least the cutoff as frequent. Apply the
RadiusLift chord and the eight-bit debit. The same repeat argument
works, including when moving the second hit later improves the score.

For each trial divide its expected lower score, after deducting the
repeat cost and 280, by (t−1)k. Multiply by its weight. Outside the
exceptional event the sum is nonpositive. Add the two nonnegative
multipliers times the averages of m/(ny)−1 and y−k/m, respectively.
This keeps the sum nonpositive.

For each of the t−1 slots after the anchor take one coordinate for B
and one for A. Let u(y) be the probability of at least two or at
least one hits respectively among the i previous slots, set to zero
below the cutoff. Write μ = E_ν u. The conditional quadratic from
RadiusMoments gives the following lower bound on the expected clipped
fraction, with c,b,h the real coefficients returned by the checker
after scaling.

    c + b μ − h(μ² + η E_ν v),
    v(y) = u(y)(1−u(y)) y/(1−y).

Use the upper extension at y=1 as in RadiusSpectral. Take center z
within 10⁻⁷ of E_ν₀ u, computed as below. The same lower bound equals

    E_ν [c + h z² + (b−2hz)u − hηv] − h(μ−z)².

Define F(y) by adding the pointwise terms in the combined score
without the final squared losses. Let V(y) have coordinates u(y)−z.
For each coordinate let γ be the trial weight times
m h c_B / ((t−1)k) for B or the corresponding expression with c_A
for A. Use the rounded coefficients of RadiusZones. Round γ upward
to units of 10⁻⁸ and use these as diagonal weights in the squared norm.
The combined estimate is

    E_ν F ≤ ‖E_ν V‖².                                      (1)

The first directed check proves F(y) > .156 for every 0 < y ≤ 1.
The weights sum to 80.13425475. Hence

    max_coordinates |E_ν u − E_ν₀ u| > .044,                 (2)

since 80.13425475 · .0440001² < .156. All observables are increasing
in the weak sense with values in [0,1], so their average differences
are bounded by the supremum of tail mass differences.

## Projecting to seven averages

Let P be orthogonal projection in this weighted norm onto the span
of seven vectors approximating V at frequencies

    .000912, .006999, .003299, .003999, .007, .005499, 1.

Use the midpoint of the two integer enclosures at each frequency
rounded to units 10⁻⁴ as in the checker. The second pointwise test
is F(y) > .1 + ‖(I−P)V(y)‖². By Jensen and (1),

    ‖P E_ν V‖² > .1.                                      (3)

In particular only the seven averages of the weighted inner products
of V with these spanning vectors are needed to evaluate (3). This
argument does not assume the law itself has a small support.

## Directed checks

Run `python radius_projection.py` with NumPy and assertions enabled.
The checker verifies the auxiliary chain, including its independent
last test which is unused here. It reuses the order-eight quadratics
of RadiusZones. The zero-hit recurrence at scale 10¹⁴ rounds down,
giving the same error bounds as there. To compute z, average the
upper endpoints for the four reference frequencies with their
weights and round down at this scale. The largest possible tail
error, allowing i²+i+1 units, is below 10⁻⁷.

For a frequent site let H be its probability of at least two hits
in t slots, and L the sum of those probabilities for 1 through t−1
slots. Then L is the expected number of slots after the second hit,
counting zero if absent. The site contribution divided by y is

    [a₀ H + c_f ((t−2)H−L) + c_r L]/y + β L.

Use the signed endpoints of each term. At a zero left endpoint
drop the positive terms and use H ≤ binom(t,2)y². For other sites
the expected log multiplicity is increasing, so evaluate at the
left endpoint before dropping contributions above 29 hits. All
intervals split at the cutoffs, using the right branch for equality.

The checker bounds the residual by distance to one explicit linear
combination of the seven vectors per interval. A floating-point solve
proposes integer coefficients in units of 10⁻⁴. Only their directed
integer residual enters the test. The componentwise upper distances
in units of 10⁻⁴ are at most 30,000, so their weighted sum of squares
in integer units is at most 100 · 10⁸ · 30,000² < 2⁶³. The clipping
arrays use scale 10⁸ with the variance product checked before the
large multiplication. Each quadratic slope has magnitude at most
10 and curvature at most 5. All final combinations use Python integers.
