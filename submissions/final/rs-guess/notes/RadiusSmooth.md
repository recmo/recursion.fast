# A three-average test at 67,322 agreements

Use n = 12,582,912 independent uniform draws from the field of size
2⁶⁴. Use distinct locations on the union of the marks. Each distinct
polynomial tuple of degree below 24,838 marks m = 67,322 matches with
the same table. All these choices may follow the draws.

Suppose the list has more than 2⁷⁷ tuples. At any maximizer of the
[entropy objective](RadiusMoments.md) with η = .116, give each site
of marking probability y mass y/m. Write ν for this law of y.
Outside an event of probability at most **989 · 2⁻²⁸⁰**, every such ν
satisfies the three-average inequality (1) below. In particular it
cannot be any of the following distributions.

* Start at the [reference law](RadiusProjection.md) with masses
  .135, .030, .035, .800 at .000955, .0035, .0049, .028 respectively.
  Split each mass arbitrarily within ±16% of its frequency and
  then relocate up to .001 of the total mass anywhere. Other allowed
  combinations are ±14% with .007 relocated or ±10% with .018 relocated.
* Put any mass from .790 through .820 in the upper interval in
  a row below, with the remaining mass in the lower interval.
  Then relocate up to the indicated mass anywhere.

| Lower interval | Upper interval | Relocation |
|---|---|---:|
| (0, .0030] | [.0260, .0310] | .001 |
| (0, .0025] | [.0255, .0315] | .002 |
| (0, .0034] | [.0270, .0290] | .002 |

Any mixture of all these cases is also excluded. For example, the
lower interval can hold a continuous spread of frequencies at the
level of the inequality. There is no lower cutoff on positive y.
The conclusion is conditional on the frequency profile. The
unrestricted bound from [RadiusClosure](RadiusClosure.md) still uses
72,000 agreements.

## Randomize the site description in the lower bound

Use the five [trials](../radius_smooth.json) in the format of
[RadiusProjection](RadiusProjection.md), sharing the 984 auxiliary
trials of [RadiusLift](RadiusLift.md). For a trial whose first
parameter in real units is d, set

    φ(y) = min(1,max(0,2y/d − 1/2))       if d > 0,
    φ(y) = 1                              if d = 0.

The counting experiment is unchanged. For the lower bound, choose
each site independently as frequent with probability φ(y), using
the pair description otherwise. Choose independently of the iid
label sample. For a fixed sample after deleting repeated labels'
marks, only the choices at multiply hit sites matter. Each assignment
there uses disjoint paths of the experiment by the site types in
[RadiusZones](RadiusZones.md). Thus if s(b) is the old lower score
for assignment b, the sum of 2^s(b) is at most 2²⁸⁰ on the good
event. Jensen applied to the log of this sum with assignment law ρ
gives

    E_ρ s(b) + H₂(ρ) ≤ 280.

Here H₂ uses bits. Independence adds the binary entropy of φ(y) at
each multiply hit site. Losing this bonus on deletion costs at most
one extra bit per deleted mark. The checker verifies the original
deletion bound with 159, leaving the full debit of 160 unchanged.
This argument uses no union bound over the assignments or over ν.

## Clipping after the random choice

Write u for an unmasked binomial tail for at least one or two hits
in i predecessors, v = u(1−u)y/(1−y) with the upper extension at 1.
For the conditional fraction S of eligible sites under the star law,
condition first on the random types. [RadiusSpectral](RadiusSpectral.md)
bounds the mean conditional variance by η E_ν φv. The conditional mean
is a sum of independent Bernoulli type indicators with coefficients
y u/m. Its variance is

    Σ (y u/m)² φ(1−φ) = E_ν [y u² φ(1−φ)/m].

The extra integrand is at most 1/(4m) and vanishes where φ is zero
or one. The conditional quadratic of [RadiusMoments](RadiusMoments.md)
applies given both the types and the predecessors, since the current
label is independent of them. Hence its unconditional bound is

    c + b μ − h(μ² + η E_ν φv + E_ν [y u² φ(1−φ)/m]),
    μ = E_ν φu.

Use centers z from the reference law and V with coordinates φu−z.
Form F and the weighted norm as in RadiusProjection, including the
extra variance debit. In the site price take the φ-weighted average
of the frequent and pair prices and add the entropy bonus times
the probability of at least two hits in all t slots divided by y.
The pooled inequality is E_ν F ≤ ‖E_ν V‖².

## Three averages

Let P project in this norm onto the span of the three rows defined
below. The directed tests establish, pointwise on 0 < y ≤ 1,

    F(y) > .155,       F(y) > .1 + ‖(I−P)V(y)‖².

Jensen on the orthogonal complement gives the necessary condition

    ‖P E_ν V‖² > .1.                                      (1)

Only the three averages of inner products with the rows are needed.
Take the midpoint approximations to V from the checker at frequencies
.000923, .004634, .011235, .999999, .055053, .003770 in that order.
Round to multiples of .0001 as in RadiusProjection. Multiply this
six-row matrix on the left by the following matrix divided by 10,000,
rounding the resulting entries again to multiples of .0001.

    1970  −235   2686  −1708  −65  −3672
    2338  −199  −3059    574   22  −2061
   −1013   −50   −124     76    3   −734

The profile tests use the first pointwise inequality directly.
Each coordinate is nondecreasing. Take the weighted sums of lower
and upper endpoints of each interval and enlarge each coordinate
range by the relocation allowance in both directions, since φu
lies in [0,1]. The squared norm using the larger absolute endpoint
in each coordinate is below .155. For varying mass it suffices to
check the two extremes by convexity, which also proves the mixture
claim.

## Reproduction

Run `python radius_projection.py --smooth` with NumPy and assertions
enabled. The checker verifies the auxiliary chain and reports 1,944
intervals and five trials. The 49 trials of the last auxiliary row
are checked but unused. The scale and arithmetic bounds are those in
RadiusProjection. The new products multiplying the variance bound by
the type probability are at most 10 · 10¹⁶ before rounding. The
profile sums of squares use Python integers. The diagonal weights sum
to 81.93828795.

On each interval enclose φ by directed rounding at the endpoints.
Use both endpoints to lower bound the linear interpolation of
the two site prices and use concavity for the entropy bonus.
For the extra variance use the uniform upper bound wherever the
enclosure allows an interior probability. The resulting conservative
lower bounds work even if the interval straddles either end of the
linear part of φ. As before, floating-point regression only proposes
coefficients for the projection distance check.
