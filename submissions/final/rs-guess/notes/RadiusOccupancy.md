# Keeping all the hits at popular sites

Use the three target rows in [RadiusExceptional](RadiusExceptional.md).
Draw n locations independently and uniformly from a set of 2⁶⁴ distinct
field elements in characteristic two. Labels are distinct tuples of
polynomials of degree below k marking m agreements each with a common
table. The union of marks must have distinct locations. All of these
choices can follow the draws.

The following implications hold simultaneously except on an event of
probability at most 3 · 2⁻²⁸⁰. Suppose there are more than 2ᵇ labels.

| Layer | n | k | m | b | Sample t | B | δ₀ | Rational rank |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| L0 | 13,369,344 | 24,838 | 45,000 | 77 | 1,282 | 909,537 | .259 | 46 |
| L1 | 5,242,880 | 1,556 | 3,180 | 77 | 6,001 | 259,502 | .292 | 160 |
| L2 | 2,621,440 | 101 | 230 | 76 | 36,358 | 76,207 | .329 | 591 |

There exists an ordered sample of t distinct labels. For occupancies
c_j discard singletons and keep every other incidence. Let

    K = (t−1)k,      T = Σ_j (c_j−2)₊.

At the generic point of a separating realization component through the
observed point, use the T local test rows of [RadiusStress](RadiusStress.md).
For every choice of local planes and bases as there, the dimension of
the dependency space is at least

    B + δ₀ (T−K)₊.                                             (1)

There is no frequency, moment or pair overlap hypothesis. The last
column bounds rational rank from below even after erasing any
floor(δ₀ (T−K)₊) test rows. A matrix with many more rows than columns
can already have this many dependencies by rank alone. Thus (1) is
most informative near T=K.

## A second sample with at most K tests

Let y_j be the frequency of site j in the whole list. Define coverage
as the expected fraction hit at least twice in t independent draws
with replacement,

    h = 1 − Σ_j [(1−y_j)^t + t y_j (1−y_j)^(t−1)] / n.

Under the indicated coverage condition there exists a sample of t
distinct labels for which one can retain min(T,K) tests by the
following global trimming operation. Preserve the first two hits at
each multiply hit site, then retain the first min(T,K) additional
hits in a fixed order across all sites. Use the resulting pattern's
own component, planes and tests.

| Layer | Sufficient h | Dependencies | Rational rank | h at constant frequency exceeds |
|---|---:|---:|---:|---:|
| L0 | .870 | 138,187 | 7 | .929 |
| L1 | .820 | 60,411 | 38 | .878 |
| L2 | .790 | 24,159 | 188 | .827 |

The second conclusion permits arbitrary concentrations as long as
coverage holds. All the indicated dependencies now survive with at
most as many rows as columns. Both conclusions concern residues.
At high occupancies their polynomial images may have kernels, so the
image conclusions of RadiusExceptional remain separate. None of these
necessary conditions excludes all oversized lists.

## A common prior for the two operations

Put p=m/n, Q=2⁶⁴, W=2^w with w=12,7,1 respectively, F=64−w.
Use base-two logs. The site prior assigns empty mass
u=(1−p)^t+tp(1−p)^(t−1) and assigns each specified mask of size
c≥2 mass p^c (1−p)^(t−c). There is no upper bucket. Use the product
prior for either operation. The same good domain event works for both
because it counts all patterns, independently of how they were found.

Apply the component count of [RadiusMultidegree](RadiusMultidegree.md)
and the weighted dimension and label count of RadiusExceptional with
no exceptional sites. In detail, for each pattern and projection
dimension bound D in 0 through the number of occupied sites, take
the indicator of a realizing component of projection dimension at most D.
Weight it by the pattern prior divided by n+1 and by

    2^(FD) ∏_{occupied j} [(W+(k−1)(c_j−1))/Q].

The sum has expectation at most one by the multidegree bound. Outside
the stated exception it is at most 2²⁸⁰ per layer. For an observed
component use its actual projection dimension, at most its anchored
coefficient transcendence degree d since occupied locations are roots
of nonzero differences. The log weight is at least Σ Fg(c_j)−Fd−24,
where c_j now denotes retained occupancy and

    Fg(0) = log u,
    Fg(c) = 64 + t log(1−p) + c log(p/(1−p)) − log(W+(k−1)(c−1)).

Let A be the retained hit count. At least (A−t(k−1))/(m−k+1)
slots are identified by their k or more retained marks. For N labels
this limits the multiplicity to N raised to t minus the number of
identified slots, even after global trimming. With
a=b/[F(m−k+1)], Jensen's inequality as in
[RadiusIdentity](RadiusIdentity.md) gives, for either operation
and any sample statistic R used below, some distinct sample with

    d + R ≥ E[Σ (g(c_j)+a c_j) − a t(k−1) + R] − 305/F.         (2)

Indeed sum the lower weights over ordered distinct samples after
dividing each by its multiplicity bound. Take logs, paying the
falling factorial term and using log N ≥ b on identified slots.
Then bound d+R by its maximum on distinct samples. To replace the
conditional expectation by the iid one, the score in bits is at most
64(n+tm)+bt because R≤tm and g≤64/F. The contribution of repeats to the iid
expectation is at most this times binom(t,2)/2ᵇ. Subtracting that
upper bound still leaves a positive expectation in each application
below, so dividing by the probability of distinctness can only help. The falling factorial costs at most 4 binom(t,2)/2ᵇ bits.
Together these cost less than one bit. This explains 305=280+24+1.

## Counting only two occupancy statistics

Write e for a lower bound on g(0). Choose α,β positive with δ=1−α−β>0
such that for every c≥2

    g(c)+ac ≥ e+α−β(c−2).

Use β=(.47−log(p/(1−p)))/F−a with the log rounded down. The degree
factor grows by at most 4/3 per step starting at c=4, and log(4/3)<.47.
Thus the minimum intercept need only be checked for c=2,3,4.
The checker uses the same lower log odds in both terms to cancel
the linear part exactly.

In the original iid sample let O count sites hit at least once, s
sites hit at least twice. Then s=tm−O−T. For X distributed as
Bin(t,p) write p₀,p₁ for its first two masses. By concavity of
the hit probability and convexity of the expected excess beyond two,

    E O ≤ n(1−p₀),      E(T−K) ≥ G = tm−2n+n(2p₀+p₁)−K > 0.

For the latter, the second derivative of a binomial expectation
is t(t−1) times the expectation of the second forward difference
at a Bin(t−2,y) count. Changing one label changes T by at most m,
so tensorization gives Var T ≤ tm²/4. Hence

    E(K−T)₊ ≤ D₀ = (sqrt(G²+tm²/4)−G)/2

by Cauchy-Schwarz on the absolute deviation from K and monotonicity.
Set C=ne−at(k−1)−305/F.

For the full pattern use R=T−K−δ(T−K)₊ in (2). The number of
dependencies is at least d+T−K since the variations of dimension d
are killed by every test. Substituting s=tm−O−T gives (1) with
any δ₀≤δ and B at most

    C + α(tm−n(1−p₀)−K) − βK − δD₀.

For global trimming use R=min(T,K)−K. The number of multiply hit
sites stays s and the excess becomes min(T,K). Thus the dependency
lower bound on that component is

    C + αnh − βK − (1−β)D₀.

Finally the rational rank bounds follow by rounding up the dependency
bounds divided by m−k, by the residue moment argument in RadiusStress.
Run `python radius_occupancy.py` for the directed checks. It uses
lower binomial masses and rounds the square root upward.
