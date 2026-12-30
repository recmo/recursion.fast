# Bounding the covariance of late hits from a few observed marks

Consider the L0 model of [RadiusMoments](RadiusMoments.md), with
n = 12,582,912, k = 24,838 and more than 2⁷⁷ distinct polynomial
tuples each marking m agreements to one table on distinct locations.
The site law below is taken at a maximum of the entropy objective.
The bounds hold deterministically given the list. The only polynomial
fact used here is that two distinct labels share fewer than k marks.

At the 14-draw target m = 67,322, this improves the second-moment
estimate for the number of late hits retained in a sample. The table
uses **two ranges of positive site frequencies** and gives the gain
summed over the first 161 slots, before the usual repair for repeated
labels. The last column compares lower bounds for the same expectation.
It does not compare the scores of optimized certificates.

| m | High range | Low range | High mark mass | Collision below | H below | Extra retained hits at least |
|---:|---|---|---|---:|---:|---:|
| 67,322 | .031–.032 | .00135–.00145 | .770–.785 | .000884 | .076738 | 6,415 |
| 67,322 | .030–.034 | .00130–.00155 | .765–.790 | .002157 | .077122 | 1,273 |
| 72,000 | .037–.039 | .00165–.00180 | .730–.755 | .000674 | .070658 | 5,745 |

The observation argument also gives an inequality for arbitrary
frequencies, below. The estimates leave the unrestricted list bound
at these targets open.

## Centering the predictor

Put p=m/n, a=k/m and η=1/9. As in RadiusMoments maximize
E_* ln y + η H_entropy(w) over probability laws w on labels.
Write X for a label's mark indicator vector, y=E X and C for its
covariance matrix. The star law picks j with probability y_j/m.
Omit sites of zero frequency. Write E_U for averaging over marks
of label U. The first and second derivative tests give

    w_U ≤ 2⁻⁷⁷ (exp(E_U ln y)/p)⁹,
    Var_w E_U v ≤ η Var_* v.                                  (1)

The first follows from comparison with uniform weights on the
original list. In particular w_U < 2⁻²¹ by the same endpoint test
as RadiusMoments. Use vector inner products divided by m and put

    M = ‖y‖² = E_* y,      F_j = E[X−y | X_j=1] = C[:,j]/y_j,
    H = E_* ‖F_j‖² = Σ_{j,l} C_jl²/(m² y_j).

Thus E_* F = 0 and E ‖E_U F‖² ≤ ηH by applying (1) componentwise.
Also E ⟨X−y,E_U F⟩ = H by conditioning on the sampled mark.

## Stratifying the observations

Given U, let c be its fraction of high marks. Round dc randomly to
an integer z with mean dc using the two adjacent integers. Draw z
independent uniform high marks from U and d−z independent uniform
low marks from U, with replacement in each range. Observe z and
the two ordered sequences, with no extra permutation. Use d=8 for
the displayed bounds. Denote the observation by O and the average
of the d corresponding F vectors by Y. Then E[Y|U]=E_U F and

    E ‖Y‖² ≤ [1/d+(1−1/d)η] H.

Indeed its conditional variance is at most that of averaging d
iid marks from U. The expected sum of the within-group variances
is unchanged. The coefficient on the squared difference of the
two group means is Var(z)/d² instead of c(1−c)/d. Adjacent integer
rounding minimizes variance among integer laws of given mean, so
compare with Bin(d,c). The same claim holds trivially at c=0,1.

Let ε bound the chance that two independent labels from the
posterior given O are identical, averaged over O. Then

    E ‖E[X−y|O]‖² ≤ a−M+(1−a)ε,

by the pair overlap bound and centering. Cauchy-Schwarz against Y
therefore gives

    H ≤ [1/d+(1−1/d)η] [a−M+(1−a)ε].                         (2)

To calculate ε, denote the high and low ranges by [l,h] and [x,y₀],
and the high mass range by [R,S]. There are at most A=floor(mS/l)
high sites and B=floor(m(1−R)/x) low ones. For each outcome o the
collision contribution is bounded above by max_U Pr[U,o], since
the sum of squared joint probabilities divided by their sum is
at most this maximum. Hence one may take

    ε = 2⁻⁷⁷ Σ_{z=0}^d A^z B^(d−z) max_{0≤j≤m}
        [(h^(j/m) y₀^(1−j/m)/p)⁹ · (1−|dj/m−z|)₊
          / (j^z (m−j)^(d−z))].

Here j counts the high marks of U. Skip zero rounding probabilities
before division and take 0⁰=1. The factor involving the geometric
mean comes from (1). In (2) use M≥Rl+(1−R)x.

## An observation rule without frequency bands

For arbitrary positive frequencies write Z=E_U y. Draw nine marks
conditionally independently from U with probability y_j/(mZ) at
each of its marks. The joint probability of U and an ordered outcome
is at most 2⁻⁷⁷ p⁻⁹ times its probability under nine iid star draws.
Indeed exp(E_U ln y) ≤ Z cancels the normalization to the ninth
power in (1). Thus the posterior collision bound is always
ε=2⁻⁷⁷ p⁻⁹ < .002 for both m values.

Write G_j = E[X|X_j=1] = y+F_j. For any vector predictors B_j
set Y to the average of B_j/y_j on the nine observations. Then
E[ZY | U]=E_U B. Put

    t_j = E[Z|X_j=1] = ⟨G_j,y⟩,
    λ_j = t_j/(9y_j) + 8η/9,      b = 8(1−η)/9.

Using the uncentered vector X gives

    (E_* ⟨G_j,B_j⟩)² ≤ [a+(1−a)ε] ·
        [E_* λ_j ‖B_j‖² + b ‖E_* B‖²].                         (3)

Indeed the left side equals (E ⟨X,ZY⟩)². For the first factor,
condition on the observation and take two independent posterior
draws. Their inner product is at most a plus (1−a) on equality.
Weight by ZZ' and divide by the posterior second moment of Z.
The constant term costs at most a. For the diagonal term, the sum
of squared posterior probabilities times Z² divided by the posterior
second moment costs at most the largest posterior probability.
Its expectation is bounded by the same joint probability calculation.
This bounds the expectation of ‖E[ZX|O]‖²/E[Z²|O]. The other
factor bounds E ‖ZY‖² by expanding diagonal and off-diagonal terms
and using (1). Apply Cauchy-Schwarz with these weights.

There is an explicit choice of predictors that eliminates B.
Write r_j = 1/λ_j, T = E_* r_j G_j, and R₀ = E_* r_j. Set
B_j = r_j (G_j − b T/(1+b R₀)). Then λ_j B_j + b E_* B = G_j.
Substitution and cancellation (trivial for zero cost) give

    E_* r_j ‖G_j‖² − b ‖T‖²/(1+b R₀) ≤ a+(1−a)ε.              (4)

For a bound involving only scalar moments, (1) applied to r gives
‖T−R₀ y‖² ≤ η² Var_* r. Indeed the coordinates of T−R₀ y are
Cov(X_j,E_U r), so by the second derivative test their squared
sum divided termwise by m y_j is at most η Var_w E_U r.
As y_j ≤ 1 this implies the stated bound. One may also multiply
its right side by max_j y_j.

## Applying the trace bound to clipping

Given i earlier iid slots, let D_j indicate at least two earlier
hits. Write u_j=E D_j, μ=E_* u and V(z)=z(1−z). Let L=Σ X_j D_j
for an independent current label. By [RadiusSpectral](RadiusSpectral.md)
Var(E_* D) ≤ W = η E_* [V(u)y/(1−y)]. At deterministic sites take
the contribution zero. That note's variance bound for L/m is

    V_old = η V(μ)+(1−η)W.

An alternative upper bound is

    V_new = η Var_* u + W + H max_j V(u_j)/(1−y_j).

To see this, expand Var(L/m) into the variance of E_U u, the
variance of E_* D and the contraction Σ C_jl Cov(D_j,D_l)/m².
The first two use (1) and W. The absolute covariance of two late
indicators is bounded by the absolute single-draw correlation times
the geometric mean of their variances. Expand in orthonormal products
of standardized indicators on the earlier draws as in RadiusSpectral.
Each nonconstant term uses at least one power of the correlation.
Put q_j = V(u_j)/(1−y_j), taking zero at deterministic sites.
The contraction is at most Σ C_jl² √(q_j q_l/(y_j y_l))/m².
Averaging both orientations by AM-GM bounds this by
E_* q_j ‖F_j‖² ≤ H max_j q_j.

In particular, without bands one can replace H max_j q_j by

    (max_j q_j λ_j) [a+(1−a)ε + b ‖T‖²/(1+b R₀)]
        − E_* q_j (2t_j−M).

This follows from (4) and ‖F_j‖² = ‖G_j‖²−2t_j+M. It leaves
conditional frequencies t_j to control. A coarse bound is t_j ≤ a,
by the atom bound and pair overlap, while E_* t_j=M. Moreover applying the
second derivative test to Z−M gives Var_* t ≤ η Var_w Z
≤ η² Var_* y, since Cov(X_j,Z)=y_j(t_j−M). The numerical
checks below use only the stratified estimate (2).

Run `python radius_posterior.py`. For each i from 2 through 160
the checker lower-bounds the variance reduction

    V_old − V_new = η(E_* V(u)−W) − H max_j V(u_j)/(1−y_j).

It uses the endpoints of the monotone binomial tail on each range,
rounding outward. Apply V at both ends for its minimum and at the
point nearest 1/2 for its maximum. For positive reduction Δ, replacing
V_old by V_new in the square-root bound for E min(L,k) gains at least

    m Δ / (4 sqrt((μ−a)²+V_old)).

This follows by rationalizing the difference of the two square roots.
Otherwise keep the original bound. The checker rounds each gain down
to an integer before summing. The comparison is with the square-root
estimate alone. Other estimates such as the conditional exponential
bounds can still win on some slots. The only floating-point proposal
in the collision calculation is verified by an integer power comparison.
