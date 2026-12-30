# A two-threshold deletion bound

Compare a list of marked sets with any list obtained by deleting marks
in place. Empty slots are allowed. A label needs to differ from the
first hitting label at the same site only at a retained second hit.
For independent draws, keep each label's first occurrence and erase
its marks on all later occurrences. An erased slot may keep its original polynomial. No
replacement labels or lower bound on the size of the support is needed.

## Counting identity

For threshold r let Xᵢ(r) count hits in slot i that have at least r
predecessors at the same site. The three thresholds 0, 1, 2 count all
hits, noninitial hits and late hits. If site j receives nⱼ hits, then

    Σᵢ Xᵢ(r) = Σⱼ (nⱼ−r)₊.

Indeed adding a hit raises the right side by one precisely when the
test passes. Under deletion each Xᵢ(r) decreases weakly. Write Δᵣ for
the total decrease. Since (n−r)₊ − (n−r−1)₊ is nondecreasing in n,

    0 ≤ Δ₂ ≤ Δ₁ ≤ Δ₀ = number of deleted marks.

This is a statement about totals. The losses need not have this order
in a single slot.

## Score

Set x = Xᵢ(1) and y = Xᵢ(2). The number of second hits is x−y.
With the prices of [§3](Radius.md#3-from-distinct-samples-to-independent-samples),
the slot pays

    aᵢ x + (βᵢ−aᵢ)y + cᴬ min(k,x) + cᵢ min(k,y).

Let H bound aᵢ above, J bound βᵢ−aᵢ above and C₁,C₂ bound the
respective nonnegative clipping prices above. Put G = max(0,H,H+J).
The clipping function is nondecreasing and one-Lipschitz. Thus
the loss summed over slots is at most

    (H+C₁)Δ₁ + (G−H+C₂)Δ₂
        ≤ (G+C₁+C₂)Δ₁ ≤ (G+C₁+C₂)Δ₀.

Only the second coefficient in the first expression needs to be
nonnegative. In particular H may be negative. The witness prices
permit J = max βᵢ − min aᵢ, recovering the existing charge exactly.
The first slot pays zero regardless of its prices.

## Averaging

Each erased slot loses at most m marks. Its repeat indicator is at
most the number of earlier copies of that label. Each pair of independent draws
is equal with probability δ = Σᵤ wᵤ². By linearity the expected
number of equal pairs is binom(t,2) δ. If every retained history has score at most
280, the independent score has mean at most

    280 + (G+C₁+C₂) m binom(t,2) δ.

The argument applies to the actual law on its positive support. The
counts on the independent side are the same two history thresholds
used by the clipping proof.

## One expectation for both thresholds

After i independent draws let fⱼ indicate that site j has at least r
hits. Given that history, Xᵢ(r)/m is the fraction of marks in f for
one fresh label. Its conditional mean is the site average of f under
p. Write Uᵢᵣ for the site average of the binomial tail and Vᵢᵣ for
the mean of min(Xᵢ(r)/m,k/m). Thus for either threshold

    E [b Xᵢ(r) + c min(k,Xᵢ(r))] = m (b Uᵢᵣ + c Vᵢᵣ).

Use (b,c) = (aᵢ,cᴬ) at r = 1 and (βᵢ−aᵢ,cᵢ) at r = 2.
Only V needs a lower bound from the clipping argument. This keeps
both signed slopes exact and avoids a separate history for exactly
one previous hit. Slot zero contributes zero for k ≥ 0, so its
prices can copy any later slot.

For a group of slots indexed by i, let uᵢ be their site tails for
one fixed threshold. If the [group inequality](RadiusCoarse.md)
gives a function g with E g ≤ Σᵢ Vᵢᵣ, then

    E [m (Σᵢ bᵢ uᵢ + c g)] ≤ Σᵢ m (bᵢ Uᵢᵣ + c Vᵢᵣ).

Only c must be common and nonnegative. In particular the pair price
may change across the group with the suffix length.
