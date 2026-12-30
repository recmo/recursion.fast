# Eliminating shared generators at sites with several hits

Use the [13/10/8 domains and marked agreements](RadiusHarmonic.md)
in characteristic two. Work over an algebraically closed extension E.
For a list of polynomial tuples let V be the E-span of differences
from one member. Each row gives the same upper bound M on the number
of labels under **either** of two separate hypotheses.

* **Growth.** dim V ≤ D and dim(V + X V) − dim V ≤ r.
* **Scalar extension.** The differences span at most r dimensions
  over E(Xʰ) inside the space of tuples of rational functions.

| Layer | m | r | D | h | M |
|---|---:|---:|---:|---:|---:|
| L0 | 45,000 | 1 | 1,100 | 16 | 33,155 |
| L0 | 45,000 | 2 | 350 | 64 | 1,099,254,025 |
| L0 | 45,000 | 3 | 100 | 256 | 36,445,767,198,875 |
| L1 | 3,180 | 1 | 65 | 16 | 161,419 |
| L1 | 3,180 | 2 | 19 | 128 | 26,056,093,561 |
| L2 | 230 | 1 | 3 | 16 | 1,016,063 |

The exceptional probability is below 2⁻³⁰² in total. The table,
space and marks can follow the draws. No frequency condition is
needed. For example, on L0 any translate of the space of polynomials
of degree below 1,100 has at most 33,155 labels. The same holds for
multiples of an arbitrary common factor in place of that space.
A list of arbitrary degree-below-k polynomials need not satisfy
either hypothesis.

At the larger list caps, [a width argument](RadiusWidth.md) covers
single generators of lengths 2,800, 180 and 11 respectively, and
rank one over E(X⁴) on L0 and L1 and E(X⁸) on L2.
For ranks one and two on L0 and L1, [a separate count](RadiusField.md)
allows arbitrary rational changes of variable in place of Xʰ.

## 1. Two sources of short polynomial vectors

In the growth case we prove the stronger bound for any family of
the form

    fᵢ = F + Σⱼ Aⱼ gᵢⱼ,     deg gᵢⱼ < dⱼ,     Σ dⱼ ≤ D,

with at most r generators Aⱼ. Here the Aⱼ and F may be rational
tuples, provided the fᵢ are polynomial tuples as required.

To obtain this representation from growth, take the decreasing
spaces Vₛ = {v : v,Xv,…,Xˢv ∈ V}. They eventually vanish by degree.
Multiplication by X embeds Vₛ/Vₛ₊₁ into Vₛ₋₁/Vₛ for s ≥ 1.
Starting at the highest nonzero quotient, carry the chosen basis
down by X and extend to a basis at each step. Each newly chosen
representative A in Vₛ starts a chain A,XA,…,XˢA. All chains
together form a basis of V by the filtration. The number of chains
is dim(V/V₁) = dim(V+XV)−dim V and their total length is dim V.

In the scalar extension case, let a count sites in the marked union
where every label has the table value, including any unmarked
agreements there. For at least two labels a ≤ k−1. Subtract the
first label and divide all differences by the product of those a
root factors. This preserves rank over E(Xʰ), since multiplication
by the same nonzero rational function is linear and injective over
that field. Each quotient lane is uniquely

    Σ_{j=0}^{h−1} Xʲ gᵢⱼ(X)ʰ,       deg gᵢⱼ < ⌈(k−a)/h⌉.

Indeed group coefficients by degree modulo h and take h-th roots.
The monomials 1,…,Xʰ⁻¹ form a basis over E(Xʰ) and the h-th power
map identifies E(X) with E(Xʰ). Thus the vectors gᵢ, using all
lanes, have affine rank at most r over E(X).

## 2. A determinant for a shared site

In both cases the labels are common affine functions of the vectors
gᵢ or their coordinatewise h-th powers, with rational coefficients.
Let the affine rank of these vectors over E(X) be r, and project to
r coordinates preserving it, by selecting independent columns of the
difference matrix. Denote the projected vectors by uᵢ. On the given
family the original gᵢ are recovered by one rational affine map.

Call a site active if some label differs from the table there.
For r+1 affinely independent labels marking an active site x, form
the determinant of their r projected differences from one of them.
It is a nonzero polynomial in X and **vanishes at x**. Otherwise
each uᵢ is an affine combination of these r+1 vectors with rational
weights regular at x, by Cramer's rule. The same weights, raised to
the h-th power in the second case, express fᵢ in terms of the
corresponding labels. Evaluating that identity makes every label
agree with the table at x. This argument never evaluates a generator
that might have a pole.

The determinant has degree below v if the r projected degree bounds
sum to at most v. Its total degree in the unknown coefficients is
at most r. The generators cost no parameters. Only the projected
vectors enter the count.

## 3. Finding enough independent groups

Induct on r within each layer and hypothesis. Put
B = ⌈50n/(m−k)⌉ and M = Bʳ, starting with one label at rank zero.
Suppose N > M labels qualify, taking a finite sublist if needed.
Any subfamily of gᵢ of affine rank at most r−1 has at most Bʳ⁻¹
labels. In the first case project this subfamily to independent
coordinates and absorb the inverse affine map into the generators.
The allowed total length increases in the preceding row. In the
second case its rank bound persists over the preceding, larger
field since the preceding power divides h. This also proves the
rank is exactly r on the full family.

Define a as in §1 for either case. Keep exactly m−a active marks
per label. Write y for the frequency at one site and z = (y−1/B)₊.
In a uniform ordering without replacement count a success when a
mark enlarges the affine span of the previous hits, including the
first hit. Until b = r+1 successes the conditional success
probability is at least z. Indeed the current span accounts for
at most Bʳ⁻¹ labels and all marks already drawn lie in it. Thus the
probability of b successes by t dominates Pr[Bin(t,z) ≥ b], by
coupling each step to an independent uniform number.

Let Sₜ be the mean number of sites with b successes. For independent
Bernoulli trials of probability z put Uₜ = E min(r,Bin(t,z)).
Deleting a random trial gives

    t Uₜ₋₁ − (t−1) Uₜ = r Pr[Bin(t,z) ≥ r+1].

Divide by t(t−1) and sum from r+1 to T. Since Uᵣ = rz and U_T ≤ r,
summing over sites gives

    Σ Sₜ/(t(t−1)) ≥ (m−a−n/B)/r − n/T.                        (1)

## 4. Counting only the projected coefficients

Set w = m−k+1 and v = D in the growth case. In the scalar extension
case take w = m and v = r⌈k/h⌉. In both cases set

    d = ⌈bn/w⌉,   T = ⌈10rn/w⌉ ≤ Bʳ,
    G = log₂(b! Q/(2v dᵇ)),   P = log₂(r Q/v).

Fix the positive projected degree bounds of sum J ≤ v and a size
r < t ≤ T. Anchor the first projected vector at zero, leaving
(t−1)J parameters. At each site give the empty choice weight one
and each b-subset of slots weight b!/dᵇ. Normalize by
Zₜ = 1 + t(t−1)…(t−b+1)/dᵇ.

For a fixed mask with s chosen subsets, the [root ordering lemma](RadiusOrder.md)
with W = v bounds the probability of nonzero determinants vanishing
at the required draws by (2v/Q)ˢ (rQ/v)^((t−1)J). Sum the solvability
indicators times their normalized priors divided by this bound.
The expectation is at most one. Except with probability 2⁻³⁴⁰ the
sum is at most 2³⁴⁰. Every sample supplies a mask by taking one
independent group at each successful site. Averaging its log bound,

    G Sₜ ≤ 340 + P(t−1)J + n log₂ Zₜ.

For completeness the normalization costs at most

    Σ ln Zₜ/(t(t−1)) ≤ (1/r + b + 1/(b+1))/(d−1).

Through d use ln(1+x) ≤ x, then sum (t−1)^(b−2)/dᵇ by integrating
over [0,d]. Above d use b ln(t/d) + (d/t)ᵇ. Summation by parts
bounds the log sum before the factor b by
Σ_{i≥d} ln(1+1/i)/i ≤ Σ_{i≥d} 1/i² ≤ 1/(d−1).
For the last term use t/(t−1) ≤ 1+1/d and integrate
dᵇ/x^(b+2) from d, giving at most (1+1/d)/(d(b+1)).
The same bounds hold for finite sums by discarding the terminal
nonpositive term in summation by parts.

Combining with (1), it suffices to check

    G ((m−a−(m−k)/50)/r − n/T)
      > 340/r + P J ln(T/r) + n (1/r + b + 1/(b+1))/((d−1) ln 2).

Use J ≤ D in the first case and J ≤ r(k−a+h−1)/h in the second.
The inequality is now affine in a. The [rational checker](radius_span.py)
verifies both endpoints 0 and k−1 for each row and hypothesis.
There are at most vʳ choices of degree bounds per size, covering
every a without specifying the removed sites. The summed trial
count is 251,593,901,037 < 2³⁸.

Run `python radius_span.py` with assertions enabled. For formalization
the only new counting ingredients beyond the root ordering lemma are
the truncated binomial deletion identity and the independent-column
projection. The projection can be stated by clearing the determinant
before evaluation, avoiding rational function specialization.

## 5. Short corrections in the rank test

Apply the same determinant count to the [rank test](RadiusPivot.md).
Use its whole-domain scalar coverage hypotheses. The **same sample**
can satisfy both its dimension bound and the following restrictions,
simultaneously for all separating scalar realizations. Fractions in
the table are of all n sites. The extra failure probability is below
2⁻³³⁸.

| Layer | Degree below d | At least three hits | Noncollinear | Collinear with at least three hits |
|---|---:|---:|---:|---:|
| L0 | 256 | ≥ 22% | < 16% | > 6% |
| L1 | 16 | ≥ 37% | < 15% | > 22% |
| L2 | 2 | ≥ 47% | < 28% | > 19% |

For each realization take a basis of **all** its anchored scalar
corrections of degree below d. Write one row per label with the basis
columns as entries. Collinearity means the hit rows have affine rank
at most one over E(X), before substituting the site. Coincident rows
count as collinear. This matters because the local equations force
collinearity only after substitution.

### Two columns suffice

At each noncollinear site choose three rationally affinely independent
hit rows. Some two columns have nonzero difference determinant there
as a polynomial. Two common linear combinations of the columns
preserve this property at every chosen triple. Indeed the product
of the finitely many determinant polynomials in the combination
weights is nonzero over E(X), and the infinite field E supplies
weights avoiding its zeros. At the observed point both columns of
hit differences are multiples of the same leading coefficient vector
from the rank test. Thus every selected determinant vanishes there.

Pad the two anchored columns with zeros to the maximum sample size
t₁. Allow an empty mask with probability 1/2 or any triple of slots
with probability 1/(2 binom(t₁,3)) independently per site. The root
ordering lemma with v = W = 2d, parameter degree two and 2d(t₁−1)
parameters gives, for the number H of noncollinear sites,

    H log₂(Q/(4d binom(t₁,3))) ≤ n + 340 + 2d(t₁−1) log₂(Q/d).

Indeed for a violating mask its probability of solvability is less
than 2⁻³⁴⁰ times its prior. This counts every sample size and every
choice of columns at once, giving the fourth column of the table.

### Keeping enough triples in the sample

For the initial t₀ iid draws let p be the coverage lower bound and
S the number of sites hit at least three times. At any frequency the
probability of exactly two hits is at most

    binom(t₀,2) (2/t₀)² (1−2/t₀)^(t₀−2) < .28,

by maximizing the binomial term. Thus E S ≥ (p−.28)n. Replacing
one label changes S by at most m since each direction gains at most
m sites. For the third-column fraction q, bounded differences gives

    Pr[S < qn] ≤ exp(−2((p−.28−q)n)²/(t₀m²)) < exp(−10) < .0001.

To see the tail estimate, expose the labels in order. Each increment
of the conditional expectation has conditional mean zero and range
of length at most m by coupling the remaining labels identically.
Its conditional log moment generating function starts at zero with
zero slope and has second derivative at most m²/4, the variance
under exponential weighting bounded by the squared half-range.
Iterate the resulting bound λ²m²/8 and use Markov's inequality at
λ = −4(p−.28−q)n/(t₀m²).

The probability of meeting the rank test's initial two-hit threshold
(p−.001)n is at least .001 by the mean and the upper bound n.
Removing the bad triple event and repeated labels (probability
below .0001 by the pair bound) leaves more than 1/4096. Conditioning
on distinctness gives a uniform ordered prefix with at least this
success probability. Extend without replacement and use exactly
the stopping and counting argument of RadiusPivot §4. Triple counts
cannot decrease. Subtraction gives the last column.

For the separate near-uniform L0 sample in RadiusPivot §5 the
conclusion strengthens to **more than 61%** with the same d.
That proof selects a sample with positive Gₜ and T ≥ (t−1)k.
Substitution at t = 1238 already forces S > .77n, and the lower
bound increases with t since aₜ decreases. The two-column estimate
applies unchanged.

The [basis degree bounds](RadiusOrder.md) force some short columns
at low rational rank. For example, at rank 351 on L2 at least 306
are constant. At higher rank the short space may still be zero.
Neither a dimension lower bound nor many constant columns alone
force noncollinear triples.

[Short polynomial relations](RadiusRelations.md) give a complementary
restriction. On the whole-domain samples the original projected
labels cannot be generated by the short columns over E(X), even
after erasing 17, 362 or 2,165 labels respectively.
