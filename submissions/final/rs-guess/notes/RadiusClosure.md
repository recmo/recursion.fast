# Charging a saturated label by the rank of all its matches

**L0 bound at 72,000 agreements.** Except with probability at most
6,254 · 2⁻²⁸⁰ over the draws specified below, every common table
admits at most 2⁷⁷ distinct polynomial tuples of degree below k
each marking 72,000 agreements. The table, marks and labels may
depend on the draws. The marked radius increases from 99.41190%
to **99.42780%**. The proof uses a random scalar assignment to
describe all the equations at a slot when few of them are independent.

Use n = 12,582,912, k = 24,838 and Q = 2⁶⁴. Here the random
locations are independent uniform **elements of the field of size Q**.
This matters for the random assignment argument. The submission's
[embedding](../../lean/PackedBundle0320.lean) maps a word from K into E2.
The labels may be tuples over an extension. Require distinct locations
on the union of the marks against a common table as usual.

In the sequential experiment of [RadiusForcedPairs](RadiusForcedPairs.md)
let L count marks on sites with at least two earlier hits. The old
argument gives log₂ binom(L,k) bits when L ≥ k by choosing any k of
them. The new one uses *all* L to decide what to charge. The extra
constraint rank can be arbitrarily small, including zero.

Here are directed lower bounds on the credit per excess hit, before
paying **six bits per slot**. The late-hit prior has common Bernoulli
rate r ≤ 1/R. The rank price log₂(Q/W) is at least P₀. All other
terms in the single-rate forced-pair score stay the same. In particular
replace β(L−k)₊ by the displayed coefficient times (L−k)₊ and subtract
six. Do not simultaneously add the optional curvature bonus.

| Max marks | Old chord | P₀ | R=20 | R=30 | R=50 | R=100 |
|---:|---:|---:|---:|---:|---:|---:|
| 67,322 | 1.504 | 48 | 2.039 | 2.171 | 2.322 | 2.517 |
| 67,322 | 1.504 | 52 | 2.106 | 2.253 | 2.417 | 2.635 |
| 74,000 | 1.385 | 48 | 1.866 | 2.000 | 2.165 | 2.388 |
| 74,000 | 1.385 | 52 | 1.925 | 2.075 | 2.261 | 2.511 |

The auxiliary domain exception is at most 286 · 2⁻²⁸⁰ once across
all uses. The comparison is local to the counting proof. A global
positive score at 67,322 has yet to be established. The protocol
cap remains 2⁷⁷. The large auxiliary counts below are only for
describing intermediate scalar polynomials.

## The adaptive experiment

Use the prior from [RadiusPrices](RadiusPrices.md). Before revealing
any locations, draw the occupied sites, their rate components and the
first two hits of each occupied site. Conditional on these choices
the remaining eligible bits are independent Bernoulli bits at their
respective rates. This follows even for a mask conditioned to have
at least two hits, since its first two hits certify that condition.
Expose a location on its second hit. Thus before a slot all eligible
sites for its late bits have known locations. Discard paths with
coincident exposed locations.

Use the same anchored linear coefficient space S as in
[RadiusSequential](RadiusSequential.md), over the base field.
A genuine tuple realization supplies solutions after scalar extension.
Consequently a pair of different labels cannot be identically equal
on S if their tuple survives. At a slot add k unconstrained coefficients
and now choose a system of late equalities by any subprobability
distribution depending on the past. Let its rank on the expanded
space be b'. Intersect with this system. If it contains b ≤ k
ordinary matches on distinct eligible sites, with b=b' for b<k,
the same min(k−b, number of second hits) fresh steps are forced.
For b=k no forced steps are needed. Write K₀=(t−1)k, B=Σ b,
A=Σ min(k,b+number of second hits), D=Σ(b'−b), and s for the
number of occupied sites.

The sequential expectation of total path mass times

    2^[F(s+B−A) − P(K₀−A−D)],  F=log₂(Q/(k+W)), P=log₂(Q/W),

over surviving paths is at most one. Indeed each nonforced fresh
step still has conditional expected factor at most one when charged
F minus P times its rank increment. The total nonforced increment
is at most K₀−A−D. Taking mixtures of past-dependent late decisions
does not change that calculation. No adaptive choice reads a fresh
location. The inequality is unconditional even if some auxiliary
bound fails, since branches with too many candidates will abort.

## Three ways to continue a slot

Fix a witness. Let H be its L late hits, M the number of eligible
sites and r_i their rates. Set

    Z = ∏ (1−r_i),   R_i = log₂(r_i/(1−r_i)),   R̄ = mean on H of R_i.

For 0 ≤ h ≤ L the total Bernoulli mass of choices of h sites inside
H and no others is at least Z binom(L,h) 2^(h R̄) by AM-GM.
For h=0 use exponent zero. In each slot use probability 1/4 for
the ordinary rule, 1/4 for the extra rank rule and 1/2 split
equally over the nine shortening rules below.

1. Choose ordinary Bernoulli bits. Abort if more than k are chosen. For the lower bound retain
   every choice of b=min(k,L) sites of H. These choices cost no
   additional information. When L<k use only this branch.
2. Require the Bernoulli mask to have size k. When L≥k, impose those k chosen matches. Write k+d for
   the rank of imposing all of H on the expanded space. Every
   k-subset is independent on the new coefficients and extends
   to a basis using d more sites of H. Sample a second subset
   among the remaining eligible sites with independent rate 2⁻¹⁵.
   A particular extension has probability at least 2^(−15d−555).
   Impose both sets. Their rank adds P d to the exponent of the
   ordinary rule. Keep distinct paths even when their final
   coefficient spaces agree.
3. For an auxiliary row (g,j,b₀) below and L≥k+g, use Bernoulli
   bits, requiring exactly k−j sites. Count choices I inside H. Draw uniformly one
   assignment of the *old* coefficients from S. The eligible table
   consists of the previous first-hit polynomial values at the
   known locations. Interpolate through I with a polynomial f₀
   of degree below k−j. On eligible sites outside I subtract f₀
   from the table and divide by the product of the linear root
   factors of I. Enumerate all scalar polynomials of degree below
   j agreeing on at least j+g remaining sites. Abort if the count
   exceeds 2^b₀ or is zero. Otherwise choose one uniformly, undo
   the transformation and impose the linear match equations at
   **all** its eligible matches. Discard the temporary assignment.

For the third rule, the old assignments admitting an extension
through all of H have codimension exactly d in S. Projection of the
kernel is injective since k matches determine the new polynomial.
Hence with probability 2^(−64d) the chosen assignment extends.
Its extension appears on the enumerated list on the good domain.
Each additional eligible equality outside the linear closure of H
holds on at most 1/Q of the extending assignments. With conditional
probability above 1/2 none holds, by M ≤ n. The imposed system then
has exactly the same kernel as H and preserves the witness, even if
the witness itself has other unmarked matches. This is why merely
guessing a scalar polynomial without controlling accidental matches
would be insufficient.

## Trading rank against description length

Drop the common log mass log₂ Z and use b=k. Apart from a common
six-bit debit covering branch probabilities and accidental matches,
the three lower bounds including the extra rank reward are

    log₂ binom(L,k) + k R̄,
    log₂ binom(L,k) + k R̄ − 555 + (P−15)d,
    log₂ binom(L,k−j) + (k−j) R̄ − b₀ + (P−64)d.

Use θ=(P₀−15)/49 on the third and 1−θ on the second. The d term
becomes (P−P₀)d ≥ 0. Take the better of this combination and the
first bound. This lower bound is uniform over the current space S,
so one can multiply the bounds through successive slots regardless
of which branch gave the larger contribution at each past history.

For equal rates subtract k R̄, leaving at least the better of the
old binomial and

    (1−θ)[log₂ binom(L,k)−555]
      + θ[log₂ binom(L,k−j)+j log₂(R−1)−b₀].

Each expression is concave in integer L≥k and is nonnegative at
k as checked numerically. Its ratio to L−k therefore decreases.
On each interval of excess counts from one breakpoint to the next,
use only rows available at the left endpoint and evaluate ratios
at the right endpoint. Breakpoints are 0, the positive multiples
of 5,000 below the maximum excess and the maximum excess itself.
This proves the displayed slopes. The six bits cover 1/4 and
1/(2·9·2), and also cover the ordinary rule when L<k.

For unequal rates take a base log odds R_* ≤ −log₂(R−1) equal to
the log odds of the base component. Write Δ_i=R_i−R_*.
The same proof uses b R_* in place of b R̄, plus the sum over H of

    min(Δ_i, (k−θ j_max) Δ_i/m),

where m is the maximum mark count and j_max the largest allowed
auxiliary dimension. Indeed the coefficient on an individual shift
is 1 when L<k, and otherwise k/L or (k−θj)/L. This gives a
conservative replacement for the rate shifts in RadiusPrices.
All bounds hold for each fixed assignment of rate components,
whose prior mass must still be paid.

## The auxiliary list bounds

The following hold simultaneously on the original random domain,
including for every adaptively chosen subset of distinct locations.
Each table on a subset can be extended to the full domain, retaining
only its marked matches. Here j is the dimension of the shortened
polynomial, v=j+g is the required number of agreements and 2^b₀
bounds the count. The proof uses the ordinary sequential argument
without any appeal to the new adaptive rule.

| g | j | b₀ | Trials |
|---:|---:|---:|---:|
| 5,000 | 850 | 4,958 | 35 |
| 10,000 | 2,200 | 4,510 | 34 |
| 15,000 | 3,800 | 4,247 | 34 |
| 20,000 | 5,500 | 4,061 | 32 |
| 25,000 | 7,300 | 3,916 | 31 |
| 30,000 | 9,200 | 3,798 | 30 |
| 35,000 | 11,400 | 3,697 | 33 |
| 40,000 | 13,600 | 3,609 | 28 |
| 45,000 | 16,000 | 3,531 | 29 |

Put p=v/n, a=j/v and η=1/440. If the count is exceeded, take
the entropy maximizer of [RadiusMoments](RadiusMoments.md) on any
finite violating list. The endpoint tests with N=2⁴⁸ in the checker
give atom mass below 1/N. For site frequencies y let the star law
give each positive site mass y/v. Then E_* y ≤ a by pair overlap
and E_* (p/y) ≤ 1 by counting sites.

In t iid slots denote by s the number of sites hit twice or more,
T the total number of hits beyond the first two, and B the sum
of counts clipped at j separately per slot. For a binomial count
with i trials and parameter y, let h_i(y) be its probability of at
least two and d_i(y) its expected excess above two divided by iy.
Both increase with y as in [RadiusCrossing](RadiusCrossing.md).
Write μ_i=E_* h_i. Then

    E s/(tv) = E_* [h_t/(ty)],   E T/(tv) = E_* d_t,
    Σ_{i=0}^{b−1} μ_i = b E_* d_b.

For a slot with i predecessors the variance of its late fraction
is at most η(1/4+2a) by [RadiusSpectral](RadiusSpectral.md).
Indeed 1−h_i ≤ 1−y² for i≥2, and the term for i≤1 vanishes.
The expected clipped fraction is at least min(μ_i,a)−e with
e ≥ √[η(1/4+2a)]/2 by the absolute deviation bound.

Take consecutive sample sizes c,b with μ_c≤a≤μ_b, starting at
c=1. For t≥b the first b slots lose at most (b−c−1)(μ_b−a)
from clipping their means. Thus E B/(tv) is at least E_* X where

    X = [b d_b+(t−b)a−(b−c−1)(h_b−a)]/t−e.

Each trial uses W=j, F=log₂(Q/(2j)), P=log₂(Q/j), q=min(.9,.19tp)
and r=min(.75,3/t). Use empty probability 1−q and probability
q r^l (1−r)^(t−l) per specified mask of size l≥2, dropping unused
mass. Keep all first pairs and choose j late hits if oversubscribed.
For β ≤ log₂ binom(v,j)/(v−j) the trimming chord pays β(T−B).
Use the sequential bound before skipping forced pairs. The resulting
score is at least

    n log₂(1−q)+A s+C B+β T−P(t−1)j,
    A=F+log₂(q/(1−q))+2 log₂ r+(t−2)log₂(1−r),
    C=P+log₂(r/(1−r))−β.

On the good event this is at most 280 for every distinct sample
by Markov. Repeats occur with probability at most binom(t,2)/N
and the rounded score is at most 132tv even then. Consequently
the star average of the following expression must be nonpositive,

    log₂(1−q)/(tp)+A h_t/(ty)+C X+β d_t
       −P a(t−1)/t−280/(tv)−132 binom(t,2)/N.

For each crossing, the certificate combines such expressions
with positive weights and adds nonnegative multiples of p/y−1,
y−a, h_c−a and a−h_b. All four adjustments have nonpositive
expectation. The result is strictly positive on 0<y≤1, a contradiction.
The terminal row with b=0 uses only p/y−1 and h_c−a to preclude
a missing crossing. This covers all laws.

## From the slot bound to the list bound

Suppose a larger list exists. Take m = 72,000 and maximize the
[entropy objective](RadiusMoments.md) with η = .110 and N = 2²³.
The same two strict endpoint tests exclude atoms of size at least
1/N. The conditional moment argument uses power nine and upper
exponents 311/100 and 59/10, since 9η ≤ 1 and these exponents
bound 9k/m and 9(1−k/m). Use both clipped counts of
[RadiusForcedPairs](RadiusForcedPairs.md), with no curvature term.

For each trial choose θ by rounding (log₂(Q/W)−15)/49 down to
units of 2⁻²⁴. Use the best available chord on each interval
as above and take the minimum slope over intervals for β. Round
each component's log odds down before applying AM-GM. The shifts
are then differences of rounded values. For the negative multiple
of the base log odds in the chord calculation we can weaken the
bound further by using the upward rounding there. The coefficient
of d remains nonnegative. Round P upward in the remaining term
−P(K₀−A), since A ≤ K₀.

In the notation of [RadiusPrices](RadiusPrices.md) replace the
positive-shift factor a by (k−16,000θ)/m. The clipped coefficients
on B and A are F+R_r−β and P−F. Pay six bits per slot, including
the anchor, and keep the conservative t log₂(nt+1) debit from
[RadiusSequential](RadiusSequential.md). For a fixed assignment
of rate components deleting one mark loses at most one unit each
of A and B. The site's bracket loses at most max(0,c_v,g_v) and
the untrimmed term loses at most 3β. The checker verifies a
combined upper bound of 160 bits, so the repeat deduction remains
160 m binom(t,2)/N.

On the good auxiliary domain a distinct sample certifies at least
the resulting path mass times rank weight. Markov's inequality
therefore bounds the probability of a score above 280 by 2⁻²⁸⁰
per trial. Outside these events, taking expectations and deducting
280 gives a nonpositive bound for every trial. The interval
certificate contradicts this simultaneously for all frequency
laws. It splits the mean of log₂((k/m)/y) into 22 bands of width
54/200 covering [0,54η], then uses the sign cuts and directed
quadratic bounds of RadiusSpectral and RadiusMoments. At each
leaf the weighted sum of trial bounds and constraints with
nonpositive expectation is strictly positive on 0 < y ≤ 1.

There are 1,097 leaves, 5,968 trial terms and 3,275 terms with
multiple rates. Adding the 286 auxiliary trials gives the stated
bound. With [L1](RadiusStride.md) and [L2](RadiusTop.md) the
total is 48,956 trials, below 2¹⁶.

## Reproduction

Run `python radius_spectral.py --closure` for the
[full interval certificate](../radius_closure_tree.jsonl.gz).
This also checks the [quadratic bounds](../radius_cclose.json)
and the auxiliary list certificates. Each compressed line gives
two consecutive band indices and the associated sign tree.

Run `python radius_closure.py` with assertions enabled. It calls
[radius_shorten.py](../radius_shorten.py) on the [integer certificate](../radius_shorten.json)
before checking the slot gains. Each certificate row stores b, a list
of (t,weight) pairs and the four adjustment weights in the order
above. Common weight scaling is immaterial. The chord and deviation
parameters are in thousandths and ten-thousandths respectively.
The checker adaptively bisects frequency intervals with directed
bounds from RadiusCrossing, using lower endpoints for positive
multiples of h and d and upper endpoints for negative ones. It
rounds P up before replacing B by its lower bound since B≤(t−1)j,
and checks positivity of the rounded A,C. Trial counts are distinct
sample sizes within each auxiliary case. The printed last column
for the slot checks is the difference of the rounded credits at
the maximum mark count before the six-bit debit.

## Modeled cost at unchanged list caps

Use the 15/11/9 layout from RadiusTop with 72,000 / 6,200 / 530
marks. The L0 ticket is 216,386,654,785,242. The minimum widths
are 235/232/233 and the model still charges 71,827,453 commitment
permutations. The mandatory tail above 28.3 million trials is below
5.69 · 10⁻²³ and the nonce exhaustion bound below 9.28 · 10⁻³³.

Run `python radius_move.py --closure --extra`. The two independent
holdouts use 200,000 samples each and seeds 571019 and 820173.
We average the means and round the larger p99 up.

| Optional windows | Mean bytes | Mean trials | Higher p99 trials |
|---:|---:|---:|---:|
| 24 | 34,775.97 | 21,871,513 | 26,195,092 |
| 25 | 34,766.78 | 22,589,337 | 27,242,728 |
| 26 | 34,757.26 | 23,280,375 | 28,290,600 |

At 26 windows the mean falls by 20.11 bytes from RadiusTop.
No holdout sample reached 32 KiB. These estimates do not measure
verifier or secure-step time. Run `python radius_move.py --closure`
for the individual one-draw reduction screen. The 1% mandatory
tail thresholds are 67,322 / 3,969 / 244. Using only 14 L0 draws
at 72,000 marks gives a 16.52% mandatory tail.
