# A list bound by sequential interpolation and shortening

Draw n sites independently and uniformly in a field of size Q = 2⁶⁴.
A label is a tuple of polynomials of degree **below** k, over any
extension field. Each label marks m agreements with a common table.
Require distinct evaluation points on the union of the marks. The
table, labels and marks may all depend on the draws. Labels in a list
are pairwise distinct.

**Claim.** Except with probability at most the experiment count times
2⁻²⁸⁰, every list has size at most 2ᵇ. The two rows use the same proof.

| Layer | n | k | m | b | Experiments |
|---|---:|---:|---:|---:|---:|
| L0 | 12,582,912 | 24,838 | 67,200 | 80 | 334 + 323 |
| L1 | 6,029,312 | 1,556 | 5,880 | 77 | 124 + 269 |

These are the [coarse witnesses](RadiusCoarse.md). For a smaller Lean
certificate, the [wide groups](RadiusWide.md) use the same argument
at 70,000 and 6,100 marks. They reduce the original 877 leaves and
4,803 main trials to **289 leaves and 483 trials**. The wider groups
more than halve the packed square count relative to the coarse proof.

The [original witnesses](RadiusChecks.md) use 64,000 and 5,600 marks,
81 and 77 bits, and 877 leaves with 4,803 main trials. Allowing 5%
more marks lets us [drop splits](RadiusSparse.md) and group nearby
slots, leaving 301 leaves and 592 main trials. The
[two-block argument](RadiusBlocks.md) reduces auxiliary trials from
2,099 to 642. The [group mean inequality](RadiusCoarse.md#one-square-for-the-group-mean)
uses one corrected square per threshold and group. It needs no
recursive branch search or intermediate secants.
The [batched sign test](RadiusBatch.md) checks 16 endpoints together
without changing the agreement. [Reusing both halves of a cell](RadiusPipeline.md#reuse-both-halves-of-a-cell)
reduces the number of packed squares by 86,510 while retaining
the same 301 trial leaves and the same grid.
The [uniform history bound](RadiusRange.md) removes affine products
from the history calculation and measures range construction in Lean.
A [single lower bound](RadiusBinaryBlocks.md) and a uniform error
allowance replace separate upper and lower block recurrences.
The [current certificate plan](RadiusPipeline.md) checks all leaf
covers together and derives the endpoint scores in one cell order.
[Integer price checks](RadiusPrices.md) certify the group logarithms
and avoid rational accumulation across trials.

The [frequency-scaled auxiliary proof](RadiusScaled.md) multiplies the
site score by its frequency before interpolation. The resulting
polynomials use a common signed correction, including at zero.

The [pair chord](RadiusPairChord.md) further reduces the auxiliary
part to 458 trials and 326 crossings with the same main parameters.
The table uses the pair chord. The original two-block checker
retains 485 and 157 auxiliary trials for comparison.

**Proof idea.** A second hit at a site exposes a fresh field element.
Further hits constrain the next polynomial by interpolation. Sections
1–3 bound the score of any realized sample. Section 4 chooses a law
on labels by maximizing a sum of roots of products of site weights.
Sections 5–6 use that law to force a larger score if there are too
many labels.

**What Lean checks.** The [auxiliary protocols](RadiusPowerBlock.md#one-protocol-per-distinct-auxiliary-trial)
prove all 28 scalar bounds in dependency order. They use the same
site draws as the main layers. Only the sites used in each shortening
step have to be distinct. For each main trial Lean checks the
[slot inequalities](RadiusExposure.md), constructs the trace from the
marks and proves the [exception bound](RadiusProtocols.lean.in).
Lean also constructs the maximizing law and bounds its collisions.
The [grouped score](RadiusGroupBridge.lean.in) applies the clipping
bounds to both hit thresholds. Lean checks the rounding, the signs of
the collected coefficients and the [coverage of all leaves](RadiusLeafOrder.lean.in).
The [telescoping proof](RadiusTelescope.md) gives exact scalar
columns with no recursive powers of pairs. For the [wide parameters](RadiusWide.md#what-lean-proves),
Lean checks all 289 main leaves on L0 and L1. The
[L2 block argument](RadiusL2Groups.md) replaces 377,809 predecessor
positions with 1,560 blocks across the 101 trimmed trials.
The [combined theorem](RadiusCombined.lean) bounds the probability
that any of the three lists exceeds its cap by **1,267 · 2⁻²⁸⁰**.
The scalar proof is too slow for the competition build.

## 1. Charge rank only when a location is fresh

Fix a trial length t and 1 ≤ W < Q−k. Use base-two logs for prices.

    K = (t−1)k,    F = log(Q/(k+W)),    P = log(Q/W).

Consider t slots. Require distinct labels among slots carrying marks.
Subtract the first polynomial from all of them.
View their coefficients as vectors over the base field. Applying
any base-field linear functional to all coefficients commutes with
evaluation at a base-field point. It therefore preserves all matches.
For two different labels some coefficient difference is nonzero,
so some functional separates the two polynomials. Different pairs
may use different functionals.

Keep the space of scalar solutions to the equations so far, initially
zero. In each subsequent slot add a polynomial of degree below k.
At a hit impose equality with the earliest hitting label at the site.
Give a solution space of dimension u the budget ρᵘ, where ρ = Q/W.
The terminal payoff one fits every budget.

Number slots 1 through t and let i run from 1 to t−1. Independently
at each site assign probability qᵢ to **each** first pair ending in
slot i+1. There are i choices for its first hit. Leave the site
empty with probability e = 1 − Σ i qᵢ > 0. Singletons need no
equations. Reveal a location only on its second hit. Before revealing
the dᵢ second hits in a slot, sample a set J of late equations by the
law in §2. It sees only sites with two earlier hits.

**Initial equations.** Add to J the first min(dᵢ,k−min(k,|J|))
fresh sites, in a fixed order. Call the resulting set I. Abort if
two locations in I coincide. Write u for the old dimension and v
for the dimension after imposing I. Then

    v ≤ u + (k−|I|)₊.

Indeed for each old assignment remove the |I| prescribed evaluations
by the [one-site division argument](#2-one-shortening-inequality).
Each solution is determined by the old assignment and at most
(k−|I|)₊ residual coefficients. Counting them proves the inequality.

Multiply the payoff by ρ^((u−v)₊−(k−|I|)₊). This takes the budget
ρᵛ back to at most ρᵘ. No rank computation at each skipped site is
needed.

**Remaining fresh sites.** Before each test discard the path if the
pair agrees identically on the current solution space. Otherwise fix
a solution separating it. Except at fewer than k roots of its
difference polynomial, imposing the equality strictly drops dimension.
For current dimension h and next dimension h(z) at fresh location z,

    Σ_z ρ^h(z) ≤ (k + Q/ρ) ρʰ = (k+W) ρʰ.

Thus multiplying the payoff by Q/(k+W) pays for one test. Average
over the fresh coordinate and sum over the sampled late equations.
Backward induction bounds the expected total payoff by one.

**Witness contribution.** Use the actual first pairs. Let Lᵢ count
eligible hits in slot i+1 and put

    Bᵢ = min(k,Lᵢ),   Aᵢ = min(k,Lᵢ+dᵢ),   s = Σ dᵢ.

All retained paths in §2 satisfy min(k,|J|) = Bᵢ. Hence
(k−|I|)₊ = k−Aᵢ and there are dᵢ+Bᵢ−Aᵢ remaining tests.
The scalar projections of the witness survive each test, so no
retained path is discarded. The positive part (u−v)₊ supplies
the extra rank reward in §2. The other factors across slots give

    F(s + Σ(Bᵢ−Aᵢ)) − P(K−Σ Aᵢ)

bits. Markov at 2²⁸⁰ costs one exception per trial. The realized
witness determines which terms to retain in the lower bound. There
is no union bound over witnesses, tables or sampling laws in §4.
The [exposure proof](RadiusExposure.md) gives the finite-sum
argument and its current Lean scope.

## 2. One shortening inequality

Suppress i. Let H be the set of L late hits among M eligible sites.
Use odds o = r/(1−r) and R = log o. The reference mass for B hits is
oᴮ/(1+o)ᴹ. Use an ordinary Bernoulli mask. Retaining
all B-subsets of H earns log binom(L,B) over the reference mass.

For L = k+x, let Δ be the old dimension minus the dimension
after imposing **all** of H. The ordinary mask uses only k of these matches and earns no Δ.
An earlier auxiliary bound (g,j,b), with j < k and g ≤ x, limits scalar
polynomials of degree below j with j+g agreements to 2ᵇ. The following two branches
start with independent Bernoulli choices on all M sites, with odds
specified below. Abort unless exactly c sites were chosen. For the
lower bound count every c-subset of H at its original probability.

* **Complete the equations, c = k.** Project the solution space for
  the chosen k sites to the preceding space A. This is injective by
  interpolation, so the dimension is at most dim A. The solution
  space for H has dimension dim A−Δ. While the current space is
  larger, add one equation from H that strictly shrinks it. At most
  Δ additions suffice. The experiment samples remaining eligible sites
  at rate 2⁻¹⁵. Selecting exactly those additions has mass at least
  2^(−15Δ−555), since (1−2⁻¹⁵)ⁿ ≥ 2⁻⁵⁵⁵. For an integer proof use
  (32767/32768)⁴⁰⁹⁶ ≥ 1103/1250 and
  (1103/1250)³⁰⁷² ≥ 2⁻⁵⁵⁵. The product 4096 · 3072 is
  the maximum n. Both inequalities are [checked in Lean](RadiusTilt.lean).
* **Shorten, c = k−j.** Draw uniformly from the base-field
  kernel of the preceding constraints.
  List the possible new base-field polynomials of degree below k
  that agree with the sampled assignment at all c chosen sites I
  and at least k+g eligible sites in total. Give each candidate
  one of 2ᵇ slots and sample a uniform slot. Abort on overflow or a
  vacant slot. Impose every eligible match of the chosen polynomial
  and discard the temporary assignment.

**Why the list fits.** Remove one chosen site at a time. At location
a with prescribed value u, replace each candidate p by its quotient
on division by X−a. The remainder is u, so the map is injective.
At every remaining location z replace the table value y by
(y−u)/(z−a). Each remaining agreement survives. After k−j removals
the candidates have degree below j and at least j+g agreements with
one common table. The auxiliary theorem bounds their number by 2ᵇ.
The same proof with k removals gives uniqueness, since the only
polynomial of degree below zero is zero.

**Count successful draws.** Let V be the space of solutions for H.
Projection V → A is injective by interpolation, and |A| = Q^Δ |V|.
Each eligible match equation restricts to a linear functional f on V.
For nonzero f choose w with f(w) ≠ 0. The map
(v,s) ↦ v+sw injects ker f × F into V. At most n|V|/Q solutions
therefore satisfy any equation that does not vanish identically on V.
Call the others clean. Since 2n ≤ Q, at least half are clean.

For each clean solution the new polynomial is on the list since
L ≥ k+g. The auxiliary theorem applies to this partial table by
filling unused entries arbitrarily. All counted sites are eligible
and hence have distinct evaluation points. The resulting match set
contains H and imposes only equations vanishing on V, so its solution
space equals V. Distinct clean solutions give distinct pairs of old
assignment and slot by injectivity of projection. Out of |A|2ᵇ
equiprobable pairs, at least |V|/2 succeed. This gives
2^(−1−b−64Δ) directly, including the accidental-match fee.
The [path-count proof](RadiusShorten.md#counting-paths) uses no
conditioning on a randomly chosen solution.

**Rational odds suffice.** Fix a rational θ for the trial with
0 ≤ θ ≤ min(1,(P−15)/49).
Give the two branches weights 1−θ and θ in the log lower bound.
Set h = k−θj and use odds o c/h in branch c. Weighted AM–GM gives

    (1+ok/h)^(1−θ) (1+o(k−j)/h)^θ ≤ 1+o.

For θ = t/2²⁴ this follows from [24 halvings of the weights](RadiusShorten.md#dyadic-weights).
Thus the M zero factors cost no more than in the reference mass.
The numerator contributes −θjR plus

    G = (1−θ)k log(k/h) + θ(k−j) log((k−j)/h).

Both branches recover the full rank on the counted paths. The
extension costs 15 bits per extra rank and shortening costs 64, so
the reward leaves (P−15−49θ)Δ ≥ 0. Taking the better branch
dominates their weighted log average. A valid credit is therefore

    (1−θ)(log binom(k+x,k)−555)
      + θ(log binom(k+x,k−j)−jR−b) + G.

**Choose before exposure.** Give the ordinary mask and both
options of each row one slot each in a uniform six-bit draw. At
most 1+2·20 = 41 slots are used. Abort on the others. Whichever
branch gives the best bound after seeing H, the experiment has
already assigned it mass 1/64. Including the accidental-match fee
costs at most seven bits in each of the t−1 rounds.

**Check only endpoints.** Fix β,D ≥ 0. Cover [0,m−k] with
successive closed intervals. Start with the ordinary credit
log binom(k+x,k) on [0,u]. Each later interval [g,v] starts at
the gap of one auxiliary row and uses its credit above. Check
credit ≥ βx−D at both ends of each interval. At zero this is automatic.

For fixed c, the consecutive ratios (k+x+1)/(k+x+1−c) decrease.
Thus the increments of each credit minus the line are nonincreasing.
If it ever fell below zero, the step into the negative region would
be strictly decreasing and every subsequent step at least as steep,
contradicting the right endpoint. This proves the uniform lower bound

    β(L−B) − (D/k)B.

Indeed B = min(L,k). For L ≤ k the ordinary credit is zero and
the bound is nonpositive. Otherwise B = k and the bound is βx−D.
The [integer endpoint checks](RadiusShorten.md) use the same β as
the main score, including any cap imposed by the trial.

## 3. From distinct samples to independent samples

Multiplying the first-pair masses, the Bernoulli factors and the
rank estimate gives the following score in bits.

    aᵢ = F + log(qᵢ/e) + Σ_{j>i} log(1−rⱼ)
    cᵢ = F + Rᵢ − βᵢ − Dᵢ/k,    cᴬ = P−F
    score = n log e − PK − 7(t−1)
          + Σ (aᵢ dᵢ + βᵢ Lᵢ + cᵢ Bᵢ + cᴬ Aᵢ).

Each pair starts paying factors (1−rⱼ) in the **next** slot. To
verify the suffix term, [subtract the remaining suffix](RadiusExposure.md#a-prefix-potential-for-the-suffix-price)
once per exposed site at every prefix. Its difference contributes
exactly the mask price at each step. The first-pair law already
accounts for the pair counts, so there is no separate counting fee.
Directed rounding lowers F and raises P because s+Σ(Bᵢ−Aᵢ) ≥ 0
and Σ Aᵢ ≤ K. Compute θ using a lower bound for P. Use upper log
odds in the negative shortening term and lower log odds in cᵢ.

Outside the trial exception every such marked history scores at most
280. Draw labels independently with law w and collision probability
δ = Σ wᵤ². Erase the marks of each label after its first occurrence,
keeping every slot and polynomial in place.

Write xᵢ and yᵢ for hits with at least one and two predecessors
respectively. Then dᵢ = xᵢ−yᵢ, Lᵢ = yᵢ, Aᵢ = min(k,xᵢ),
Bᵢ = min(k,yᵢ). Each count decreases weakly. The total decreases
satisfy Δ₂ ≤ Δ₁ ≤ Δ₀, where Δ₀ counts deleted marks. Indeed a site
with h hits contributes (h−r)₊ to threshold r, so each unit decrease
of h costs one exactly at the thresholds below h.

Put H = max aᵢ, l = min aᵢ, G = max(0,H,H−l+max βᵢ). Since
βᵢ−aᵢ ≤ G−H and clipping is one-Lipschitz with nonnegative prices,
the [total loss](RadiusDeletion.md) is at most

    (H+cᴬ) Δ₁ + (G−H+max cᵢ) Δ₂ ≤ C Δ₀,
    C = G + max cᵢ + cᴬ.

This also holds for negative H. Each erased slot costs m marks
and is charged to an equal pair of draws, each pair equal with
probability δ. Hence for independent draws

    E score − 280 − C m binom(t,2) δ ≤ 0.                     (1)

## 4. Choose the law once

Here is a construction of the label law from one finite maximum. It works
for both main layers and every auxiliary row. We need a local maximum
for the variance estimate and a global one for the main moment estimate.

Take a finite list larger than 2ᵇ. Write p = m/n, a = k/m,
d = A/B = 1/η for positive integers A,B and H = mB. For label u
let Eᵤ denote the uniform average over its m marks. For nonnegative
site weights x with sum m put

    Gᵤ(x) = (∏_{j marked by u} xⱼ)^(A/H),    Z(x) = Σᵤ Gᵤ(x).

Maximize Z. For an auxiliary row only, restrict Eᵤ x ≤ T = a
for every label, with N = 2⁴⁸ and d = L. The uniform vector p is
feasible and gives Z > 2ᵇ pᵈ. Existence uses compactness alone.
The feasible region is closed in the box [0,m]ⁿ. Take the nonnegative
H-th root of the A-th power of each product. Continuity gives a
maximum. All subsequent comparisons use the natural-power identity
Gᵤ(x)ᴴ = (∏ xⱼ)ᴬ on the marks of u.

At a maximizer define wᵤ = Gᵤ(x)/Z and let yⱼ be the probability
that a w-label marks j. Then Σ yⱼ = m. Root counting gives

    Eᵤ y ≤ (k−1)/m + wᵤ,    Eᵤ y ≤ a + (1−a)wᵤ.

On auxiliary rows, AM–GM gives Gᵤ(x) ≤ Tᵈ. The checked inequality
N Tᵈ < 2ᵇ pᵈ implies wᵤ < 1/N. Since m ≤ N, the first overlap bound gives
Eᵤ y < (k−1)/m + 1/N ≤ a. Thus every constraint is strict at y.
This uses the one-mark saving from distinct polynomials. The
[Lean proof](RadiusPairLimit.lean) checks the smaller threshold
N (kn)ᴸ < 2ᵇ (m²)ᴸ directly.

**Self-consistency by a midpoint.** The vector z = (x+y)/2 is
feasible. For a positive-weight label apply ordinary AM–GM to H
copies of Gᵤ(z)/Gᵤ(x) and A copies of xⱼ/zⱼ for each mark.
All denominators are positive and the product is one by definition.
Rearrange and multiply by Gᵤ(x) to get

    H (Gᵤ(z) − Gᵤ(x)) ≥ A Gᵤ(x) Σ_{j marked by u} (yⱼ−xⱼ)/(xⱼ+yⱼ).

Set 0/0 to zero. The same inequality holds for a zero-weight label
by nonnegativity. Sum over labels and use Σ y = Σ x to obtain

    0 ≥ H (Z(z) − Z(x)) ≥ (A Z(x)/2) Σⱼ (yⱼ−xⱼ)²/(xⱼ+yⱼ) ≥ 0.

Indeed 2yⱼ = (xⱼ+yⱼ) + (yⱼ−xⱼ), and the linear terms cancel.
Thus x = y, including sites outside the support.
[RadiusMidpoint.lean](RadiusMidpoint.lean) proves this implication
from the product identities, hit counts and midpoint comparison.
Its AM–GM lemma uses the scalar log tangent to prove the ordinary
product inequality without expanding the repeated factors.

**Use only positive labels.** The same maximization suffices for
the local and global tests. After the midpoint argument discard the
labels with Gᵤ(x) = 0. This preserves Z and every hit count at x.
At a competitor the discarded summands are nonnegative, so omitting
them preserves the upper bound Z. For auxiliary rows the strict
constraints at y = x hold in a neighborhood by continuity and
finiteness. Thus the retained labels admit every sufficiently close
simplex competitor. Main rows admit the entire simplex. No second
optimization or perturbation of zero weights is needed.

[RadiusPeak.lean](RadiusPeak.lean) checks attainment, normalization,
the midpoint comparison and restriction to positive labels.
[RadiusCaps.lean](RadiusCaps.lean) checks the auxiliary construction
given the row inequalities. For the AM–GM step on the marks reuse
the product-one argument with factors xⱼ/T and one balancing factor
Tᵐ/∏ xⱼ. If a factor vanishes the product bound is immediate.

For a main row, check a+1/N < T and max(1,N Tᵈ) < 2ᵇ pᵈ.
If wᵤ = s ≥ 1/N then s Z ≤ (a+(1−a)s)ᵈ. The right side is convex
on [1/N,1] and strictly below the line s Z at both endpoints.
This contradiction proves the same atom bound for the main rows.

| Layer | b | η | N | T | cut | inverse collision bound below / above cut |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 80 | 1/10 | 295,000 | .371 | .20 | 14,000,000 / 295,000 |
| L1 | 77 | 71/500 | 524,288 | .278 | .18 | 9,000,000 / 524,288 |

For the [collision tilt](RadiusRationalTilt.md) only, use
T′ = .389 on L0 and .278 on L1. The proof uses T ≤ T′. The original
L0 witnesses used T = T′ = .389 and b = 81.

Write E for the site law yⱼ/m on positive sites. We have E(p/y) ≤ 1
by counting sites. In every row N ≥ m. The atom bound alone gives
Eᵤ y ≤ (k−1)/m + 1/N ≤ a for **each** label. Averaging gives E y ≤ a
without invoking a collision estimate. [RadiusLayerHistory.lean](RadiusLayerHistory.lean)
checks both site bounds and applies the clipping tables to the
constructed laws.

### One inequality for variance and collisions

For a nonnegative site function f with E f > 0 substitute
xⱼ = yⱼ fⱼ / E f into maximality. This gives

    E_w Gᵤ(f) ≤ (E f)ᵈ.                                      (2)

For auxiliary rows this holds near f = 1 by strict feasibility.
For main rows it holds everywhere. For an algebraic check when
f = hᴴ and h ≥ 0, set C = E f and choose D > 0 with Dᴮ = Cᴬ.
At the normalized vector y f / C the candidate objective terms are

    Gᵤ(y) (∏_{j marked by u} hⱼᴬ) / D.

Raising to H verifies the defining product identities because
Dᴴ = C^(mA). The sum cannot exceed Z(y). Divide by Z(y), multiply
by D and raise to B. It suffices to do this on the positive support
of w, since discarding other candidate terms only reduces the sum.
[RadiusMaximum.lean](RadiusMaximum.lean) checks this normalization
and the neighborhood needed for the variance comparison. Three
consequences suffice.

* **Variance.** For any real site function g put fⱼ = (1+t gⱼ)ᴴ
  and raise (2) to B. For sufficiently small positive t,

      (Σᵤ wᵤ ∏_{j marked by u} (1+t gⱼ)ᴬ)ᴮ ≤ (E (1+t g)ᴴ)ᴬ.

  Write each factor exactly as 1 + at + t² R(t)/2 with R continuous
  at zero. Store the pair (a,R(0)). A weighted mean takes the mean
  of the pairs. Multiplying pairs (a,b) and (c,d) gives
  (a+c,b+d+2ac). Thus a product of linear factors has pair
  (Σa,(Σa)²−Σa²). This rule handles the outer powers too.

  Write J = mA and μ = E g. Since E_w Eᵤ g = μ and BJ = AH,
  the first coordinates on both sides equal BJμ. Cancel them,
  divide by t²/2 and pass to zero. The second coordinates give

      B(J² E_w (Eᵤ g)² − J E g²) + B(B−1)J² μ²
          ≤ AH(H−1) E g² + A(A−1)H² μ².

  Collecting terms gives Var_w(Eᵤ g) ≤ (B/A) Var(g).
  [RadiusQuadratic.lean](RadiusQuadratic.lean) checks this comparison
  starting from the displayed local polynomial inequality. Substituting
  g = y b gives the one-label bound used in §5.
* **Clipping.** For 0 < D ≤ d, apply (2) to f^(D/d) and use
  concavity of that power. Thus E_w (∏ fⱼ)^(D/m) ≤ (E f)ᴰ.
  For an indicator with site mean S and label mean X, take f equal
  to 1/r on the set and one elsewhere. Then
  E_w r^(−DX) ≤ (1−S+S/r)ᴰ, also for the complementary set.
* **Collisions.** Set r(y) = 1+3(y−T′)/4096 and z = y/r(y)⁴⁰⁹⁶.
  Since Eᵤ y ≤ T ≤ T′ we have Eᵤ r(y) ≤ 1 and r(y) > 0. By AM–GM
  the product of those factors on the marks is at most one.
  Thus Gᵤ(y) ≤ Gᵤ(z). Hence δ = E_w Gᵤ(y)/Z ≤ 2⁻ᵇ (E z / p)ᵈ.
  Below the cut on E z use this bound, above it use δ ≤ 1/N.
  The four resulting denominators in the table exceed m.
  [RadiusMoment.lean](RadiusMoment.lean) reuses the normalized
  comparison with hⱼ = fⱼ^(1/H). [RadiusLayer.lean](RadiusLayer.lean)
  combines it with the [atom argument](RadiusAtom.lean) and
  [six integer comparisons](RadiusThreshold.lean). For both layers
  it constructs the law and proves the two collision bounds from the
  list size, mark counts and pair intersections.

## 5. A single variance calculation for both hit thresholds

For i preceding labels let Dⱼ indicate that site j has reached
the threshold (one for A, two for B), u(y) its binomial tail,
S = E D and X = Eᵤ D for an independent next label. Then

    μ = E u = E_history S,    Var(X | history) ≤ η S(1−S),
    Var S ≤ η E v,            v = u(1−u)y/(1−y).

Set v = 0 at deterministic sites. The first line follows from §4
with the history fixed. For the second use a single potential. At a given
history let hⱼ be the probability of reaching the threshold after
the remaining draws. For any fixed center c put

    P(h) = (E h − c)² + η E [y/(1−y) h(1−h)].

When y = 1 set the quotient to zero. Write h′ for the update after
one more label with mark bits Xⱼ. For each site h′ⱼ = aⱼ + bⱼ Xⱼ,
since the updated count either stays put or increases by one.
The old probability is hⱼ = aⱼ + bⱼ yⱼ. Thus

    E_w h′ⱼ = hⱼ,
    hⱼ(1−hⱼ) − E_w[h′ⱼ(1−h′ⱼ)] = bⱼ² yⱼ(1−yⱼ).

The expected increase of the first square in P is the variance of
E h′. It equals the variance of the label average of y b. By §4
it is at most η E[y² b²]. For y = 1 the bit is deterministic, so
set b = 0 there when applying this bound. The second term decreases
by precisely this allowance. Hence E_w P(h′) ≤ P(h).

Induct on the number of draws remaining. At zero draws h is the
indicator itself, so the second term vanishes. At the start h = u.
Taking c = μ gives the claimed variance bound. This proof works
for any binary function of the final hit count at each site.
[RadiusHistory.lean](RadiusHistory.lean) checks this induction on
the positive support of the law, the mean, and both tail formulas,
assuming the one-label variance bound above.

Use the [same expectation](RadiusDeletion.md#one-expectation-for-both-thresholds)
for both thresholds. For threshold r let Uᵢᵣ be the site mean of the
tail and Vᵢᵣ = E min(X,a). Then slot i has expected payment

    m [aᵢ Uᵢ₁ + (βᵢ−aᵢ) Uᵢ₂ + cᴬ Vᵢ₁ + cᵢ Vᵢ₂].

The difference of the tails is i y(1−y)^(i−1). Only the clipped
terms need lower estimates.

## 6. The finite inequalities

The same contradiction closes every row. Each trial contributes a
lower estimate of (1). Form a nonnegative linear combination of
these estimates and constraints of nonpositive mean. If its integrand
is strictly positive throughout 0 < y ≤ 1, the assumed law cannot
exist. A cut on an expectation adds the corresponding signed
constraint to each child. Both children must pass. Only the distinct
fixed trials require probability budget.

The main calculation first selects a [log band](RadiusBand.md).
For ε = 10⁻¹⁰ and L(y) = log₂(a/max(y,ε)), the tangent inequality
for ln gives

    1−y/a ≤ L(y) ln 2 ≤ ln(a/p) + p/y−1.

The left bound holds even below ε since a ≥ 4ε. Hence the clamped
mean belongs to [0,log₂(a/p)] with no allowance. The first split
in every band selects the collision denominator. All later splits
use two-hit tail means. Lean checks the band chain, the choice of
an actual leaf and its signed constraints. The resulting
[conditional list bound](RadiusProtocols.lean.in) uses the trial
catalog from the same trees. For each selected trial take the
left side of (1), with the directed lower price of e, divided by K.
The remaining [combined inequality](RadiusPrices.md#one-inequality-at-the-selected-leaf)
says the weighted sum of these numbers and the mean of the signed
constraints is positive. We can bound the sum directly.

For the auxiliary rows use the two-hit threshold and the
[product bound on clipping loss](RadiusBlocks.md#a-polynomial-test-for-the-clipping-loss). For the main rows the same variance
bound and the indicator moment in §4 supply conditional lower bounds
on E[min(X,a) | history]. The following single rule moves a concave
quadratic from that calculation to the site test.

Write Q(S) = c+bS−hS² with h ≥ 0 for any of the three clipping
choices. The linear bound, second-moment bound and table rows all
obey one [history inequality](RadiusCoarse.md#one-polynomial-for-all-clipping-choices),

    E_history E[min(X,a) | history] ≥ Q(μ) − hη E v.

For r slots with a common clipping price and quadratic put ū = Σᵢ uᵢ/r. Let C be
the signed constraints with E C ≤ 0. For nonnegative vectors λ,ρ
and any center z use

    R = max(0, ū−z−λ·C, z−ū−ρ·C),
    J = 2zū−z²+R².

The maximum has mean at least |E ū−z|, so E J ≥ (E ū)².
Apply the square inequality to each centered slot uᵢ−ū to obtain

    Σᵢ (E uᵢ)² ≤ E [r J + Σᵢ (uᵢ−ū)²].

This includes singleton groups. The [group calculation](RadiusCoarse.md)
bounds the last sum using the range of the tails.

For the main leaves, write y = (1−t)l + th on a frequency interval.
Bound each input by affine functions of the **same** t. For affine
F,G the product differs from its chord by −t(1−t)ΔFΔG, with
ΔF = F(1)−F(0). Thus one product rule bounds every binomial term.
The squared maximum in J lies below the chord of its upper bounds
by convexity. Consequently two positive endpoint sums suffice,
even when different arguments attain the maximum at the two ends.
The [endpoint proof](RadiusChords.md) derives the bounds and the
[certificate plan](RadiusPipeline.md#reproduce) gives the replay commands.

## Scope and cost

The first two layers use 458 auxiliary and 592 main trials. For L2 take the
[590-mark cutoff proof](RadiusChecks.md#l2-with-the-same-fresh-rank-test)
at dimension 101 on 21 blocks of 2¹⁷ sites at 76 bits
and restrict to the first 19 blocks. This avoids label identification,
adaptive rank, pool thinning and the higher-power refinements. Combined
failure is at most (458 + 592 + 326) · 2⁻²⁸⁰ = **1,376 · 2⁻²⁸⁰**
by a union bound. The original two-block witnesses give 1,560 · 2⁻²⁸⁰.
The separate allowance of 20 repeat positions is unchanged.

All models use 96/46/19 blocks, 14/16/16 columns and 4/4/4 folds.
The first three use 14/11/9 draws. The [coarse layout](RadiusSparse.md#modeled-transcript-cost)
raises L0 live BEEP counts from 6/7/8/9 to 7/8/9/9 and adjusts nonce
allocation to keep the modeled aggregate search risk below 1%.
The wide layout keeps these live counts and uses 15/11/9 draws.

| Model | Marks | List bits | Mean bytes |
|---|---|---|---:|
| [Search reference](FoldSearch.md) | 62,500 / 5,600 / 510 | 77 / 77 / 76 | 34,161.12 |
| Original simplified | 64,000 / 5,600 / 590 | 81 / 77 / 76 | 34,335.31 |
| Coarse | 67,200 / 5,880 / 590 | 80 / 77 / 76 | 34,531.03 |
| [Wide](RadiusWide.md) | 70,000 / 6,100 / 590 | 80 / 77 / 76 | 34,876.84 |

The coarse model costs 195.72 bytes over the original simplified
model. Wide costs another 345.81 bytes. Neither layout produced a
proof below 32 KiB in two 200,000-stream holdouts per layout.
Verifier and secure-step time remain unmeasured for both layouts.

## Lean proof order

1. **Finite sets and linear maps.** The fresh rank test, one-site
   division, scalar projections and sums over paths are checked.
   [Trace construction](RadiusAssemble.lean), [prefix accounting](RadiusPrefix.lean)
   and the [independent score bound](RadiusExperiment.lean) are checked
   for both catalogs. [Group endpoints](RadiusSuffix.lean) supply
   the repeat bounds for every slot.
2. **Choice of law and shortening.** The law construction,
   collision bounds and history variance argument are checked.
   The [auxiliary chain](RadiusPairChain.lean) and
   [generated proofs](radius_pair_cert.py) establish all 28
   auxiliary lists in order and supply them to both main layers.
3. **Reduction to one variable.** The [scalar reduction](RadiusScalarLeaf.lean.in)
   removes the law from each site's score. The [group sum](RadiusGroupTotal.lean)
   and [rounded leaf](RadiusRoundedLeaf.lean.in) reduce the remaining
   obligation to positivity of the rounded score for every frequency
   in (0,1] at each reachable leaf.
4. **Interval checks.** The [tail errors](RadiusGroupErrors.lean),
   [perturbed endpoints](RadiusGroupPerturb.lean), [group variance](RadiusGroupInterval.lean)
   and [history factors](RadiusGroupHistory.lean) justify common
   bounds across a block. [Merging](RadiusGroupMerge.lean) preserves
   the sum. [Endpoint evaluation](RadiusGroupPlan.lean) proves
   positivity from two endpoint signs and valid bounds.
5. **Integer endpoint proof.** The [scalar checker](RadiusGroupCheck.lean)
   constructs cuts and directed columns by the [two boundary identities](RadiusTelescope.md).
   The [compiled formula](RadiusGroupCompile.lean) agrees with the scalar
   score. The [packet proof](RadiusGroupTile.lean) reduces eight intervals
   to one packed sign test with 16 lanes, size bounds and positive range
   counts. The [mask traversal](RadiusGroupBatch.lean) splits a leaf's
   assignments into batches. The [wide proof](RadiusWide.md) records
   the current verification cost and outstanding obligations.
