# A location pivot even at a repeated root

The ordinary location derivative used in [RadiusQuotient](RadiusQuotient.md)
can vanish at every marked equality. The following change of coordinates
gives a nonzero column at every multiply hit site, in binary characteristic.
The resulting rank is for a different system. Both systems give bounds
on the dimension of ordinary agreement patterns.

Use the balanced parameters from [RadiusBlend](RadiusBlend.md). As
before, locations must be distinct on the marked support, and distinct
polynomial tuples of degree below k have m marks against one table.
Neither the rank inequalities nor the extraction of samples below
requires random locations. The final probability comparison uses
independent uniform draws from a set of size 2⁶⁴.

## A bound without distributional assumptions

Any list with at least t₀ labels has a sublist of size at most t₀
such that every label has at least w marks on multiply hit sites
of the sublist. If there are s such sites, both the transformed
quotient rank and the ordinary pattern codimension are at least

    k + (1−2k/w)s.

| Layer | n | k | m | t₀ | w | Lower bound on 1−2k/w |
|---|---:|---:|---:|---:|---:|---:|
| L0 | 14,155,776 | 21,734 | 48,902 | 5,209 | 46,185 | .058828 |
| L1 | 4,980,736 | 1,362 | 3,065 | 28,958 | 2,894 | .058742 |
| L2 | 2,490,368 | 101 | 228 | 177,884 | 215 | .060465 |

Take t₀=floor(n/(m−w+1))+1 labels. Repeatedly remove a label with
fewer than w hits shared with the remaining labels. Each removal
eliminates at least m−w+1 sites from the union. Thus some labels
remain, necessarily at least two. The rank proof is below.

## Stronger bounds for nearly uniform marks

Let each site frequency be within 1% of m/n. Bound the mean positive
correlation R of [RadiusCovariance](RadiusCovariance.md) as shown.
For lists above the unchanged caps 2⁷⁷, 2⁷⁷ and 2⁷⁶, each entry (t,J)
gives a sample of t distinct labels with transformed quotient rank
and ordinary pattern codimension both at least J. Different entries
may use different samples. There is no slope distribution assumption.

| Layer | Max R | Smaller sample (t,J) | Larger sample (t,J) |
|---|---:|---:|---:|
| L0 | .001 | (850, 3,097,325) | (1,150, 3,423,093) |
| L1 | .001 | (4,150, 947,185) | (6,501, 1,200,358) |
| L2 | .006 | (30,000, 470,181) | (45,000, 551,053) |

## Coordinates and equations

Work over an algebraically closed field of characteristic two. For
tuple realizations take a scalar projection separating all labels.
Anchor one label by subtracting its polynomial, leaving K=(t−1)k
coefficients. At a site x with C≥2 hits, let e be the minimum root
multiplicity at x among all marked pair differences. Choose the unique
power of two h with h ≤ e < 2h. Use z=x^h as the location coordinate.
For unused sites take h=1. In each polynomial write

    f(Z) = sum_{a=0}^{h−1} Z^a f_a(Z^h).

The f_a here just regroup the coefficients. For this site impose
equality of all h values f_a(z) among the marked labels. This holds
because reduction modulo (Z−x)^h replaces Z^h by z and preserves the
linear independence of 1,Z,...,Z^(h−1) in the quotient. If all h
first derivatives in z also agreed, every marked difference would be
divisible by (Z^h−z)², contradicting e<2h. Thus the vectors of these
derivatives partition the hits into at least two classes.

Write A for the coefficient matrix of these equations and B for the
matrix of their derivatives in the z coordinates at the solution.
Set J=rank[A | B]−rank A. Different anchor choices and different
choices of the hit used as reference give the same rank, by invertible
changes of coefficient variables and of comparison rows.

## A triangular minor

Order the labels, anchor the first and compare to the earliest hit at
each site. Use as pivot the first subsequent hit whose derivative
vector differs from that of the earliest hit. Choose one component
of the comparison with nonzero location derivative. Every multiply
hit site gives one such pivot, and clearing its location column
affects only this hit and later ones.

Let E_i be the number of hits with at least one predecessor at that
site, and D_i the number of pivots, on the label with i predecessors.
At each nonpivot hit counted by E_i, combine the h comparison rows
with weights x^a to get an ordinary evaluation row on the current
coefficient block. Clearing from an earlier pivot changes only
earlier coefficient blocks. For hits before the pivot the location
entries were already zero. Discard all other rows of each pivot hit.
Thus min(k,E_i−D_i) independent rows remain on the diagonal block
by Vandermonde interpolation. The pivot rows give another s independent
rows using location columns. Subtract rank A ≤ K to get

    J ≥ k + sum_i min(D_i,E_i−k).

For the first table let m_i ≥ w count the label's marks on multiply
hit sites, and put a=k/w. The summand is at least

    (1−a)D_i − a(m_i−E_i)

since D_i ≤ E_i and a m_i ≥ k. The D_i sum to s, as do the
m_i−E_i, counting first hits. This proves the claimed rank inequality.

## A statistic depending only on the masks

Choose nondecreasing λ_i in [0,1] and 0 ≤ μ_i ≤ 1−λ_i. Let b_i count
second hits and d_i count second hits that are pivots. Then

    min(D_i,E_i−k) ≥ λ_i D_i + μ_i d_i
                      − (k−(1−λ_i)E_i+μ_i b_i)₊.

Indeed the two positive terms total at most D_i and at most
λ_i E_i+μ_i b_i. In the sum we may replace D_i in the first term
by b_i, since each pivot occurs no earlier than the second hit.

Average over uniformly random orders of the fixed sample. Conditional
on the C hit positions at a site, its first two hits differ in class
with probability at least 2/C. The smallest probability occurs with
class sizes 1 and C−1. Thus in the order average replace μ_i d_i by
the sum of 2μ_i/C over second hits on that label. Take this replacement
only in expectation. The resulting order-averaged lower bound, including
the initial k, depends solely on the masks. In particular it holds for
every scalar realization, even though its powers h and pivots can vary.

## Why ordinary codimension gets the same bound

Consider any irreducible family of ordinary scalar realizations on the
separating open set. At its generic point choose the powers h as above.
The field generated by z has the same transcendence degree l as the
field of locations, since the latter is algebraic over it. Write
r=rank A over the field of z. Replace the coefficient vector by a
generic vector of the kernel over this field, adjoining K−r independent
parameters. This cannot decrease the augmented rank since a minor
nonzero at the original vector is not identically zero on the kernel.
The new coefficients and z together generate a field of transcendence
degree l+K−r.

The space of derivations over the perfect ground field has dimension
l+K−r, by the square-basis argument of [RadiusTangent](RadiusTangent.md).
Acting on the generators embeds it in the kernel of the augmented
Jacobian, of dimension at most n+K−r−J for the original generic J.
Thus l ≤ n−J. This argument never differentiates the map x ↦ x^h.
Apply it to each family projecting densely to a component of the
ordinary location closure. A bound uniform over realizations therefore
gives ordinary codimension with no union charge for the powers h.
A large transformed rank at just one special realization would not
justify this step.

## Averaging the statistic

Sample t labels independently with replacement. Conditional on the
unordered sample with multiplicities, their order is uniform. Evaluate
the mask statistic even for repeats. Write l=.99m/n and h=1.01m/n
in this paragraph only. Use

    u_i = Pr[Bin(i,l)≥2],    v_i = i l (1−h)^(i−1),

with v₀=0. For a mark of the current label these lower bound the
probabilities of a late hit and of a second hit. Conditional on a
second hit the remaining t−1−i labels hit that site independently
with probability at most h. By convexity the conditional mean of
2/C is at least 2/(2+(t−1−i)h). The expected positive terms per mark
are consequently at least

    v_i (λ_i + 2μ_i/(2+(t−1−i)h)).

Put w_i=1−λ_i. Conditional on the current label, (w_i E_i−μ_i b_i)/m
averages increasing functions of the preceding hit vectors with
values 0, w_i−μ_i, w_i. Its conditional mean is at least
w_i u_i+(w_i−μ_i)v_i. Its conditional variance averaged over the
current label is at most w_i² R/4 by RadiusCovariance. For
x_i=k/m−w_i u_i−(w_i−μ_i)v_i, the expected penalty per mark is at most

    (x_i + sqrt(x_i²+w_i² R/4))/2.

Use conditional Cauchy–Schwarz, monotonicity in the mean, then Jensen
in the variance as in RadiusHermite. The combinatorial statistic is
at most n even for repeats. The i=0 penalty cancels the initial k,
and positive terms sum to at most the number of second hits. Repeats
therefore contribute less than one in expectation by the checked
collision bound. Some distinct sample attains at least the floor
of the lower expectation bound.

## Check and gap

Run `python radius_packets.py` with assertions enabled. It chooses
λ_i near 1−(k/m)/(1−(1−l)^floor(2i/5)) clipped below at zero and
μ_i to bring x_i near zero within the allowed interval. Only the
monotonicity and range checks matter for validity. Binomial powers,
the square root and all charges are rounded outwards.

The final checks use [RadiusDimension](RadiusDimension.md) with W=k
on the smaller samples. Paying for all masks with at most tm hits,
sufficient codimensions for a 280-bit margin are 8,609,881, 3,036,667
and 1,857,771. The proved bounds are below these. Ordinary codimension
can also be bounded by the direct interpolation order proof, which
does not give a numerical rank at repeated roots. Neither table here
certifies a new ordinary decoding radius or draw count.
