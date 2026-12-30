import RadiusArms

namespace RadiusEndpointSign
open RadiusSlotWord RadiusAlign RadiusAffine RadiusSign
noncomputable section

variable {ι κ : Type} (s : Finset ι) (t : Finset κ)
  (p n : ι → ℕ) (word w : κ → ℕ) (b : ℕ)

/-- All inputs are translated before packing. Only the mask requests
positivity, but the size premises hold even in unused lanes. -/
def check (a : ι → ℕ) (l u : κ → ℕ) (v : ℕ → ℕ) (mask : ℕ) :=
  let linear := b * column (fun _ => 1) + S * (∑ j ∈ s, p j * a j) -
    S * (∑ j ∈ s, n j * a j)
  test t w linear (fun k => RadiusArms.plus (word k) (u k) v)
    (fun k => RadiusArms.minus (word k) (l k) v) mask

theorem scalar_score (a : ι → ℕ → ℕ) (l u : κ → ℕ → ℕ) (v : ℕ → ℕ → ℕ)
    (hs : s.card ≤ 4096) (ht : t.card ≤ 4096)
    (hb : H-1 ≤ b+S*2^144 ∧ b ≤ H-1+S*2^144)
    (hp : ∀ j ∈ s, p j ≤ 2^80) (hn : ∀ j ∈ s, n j ≤ 2^80)
    (hw : ∀ k ∈ t, w k ≤ 2^63)
    (ha : ∀ j ∈ s, ∀ i ∈ lanes, a j i ≤ 2^63)
    (hl : ∀ k ∈ t, ∀ i ∈ lanes, l k i ≤ 2*K)
    (hu : ∀ k ∈ t, ∀ i ∈ lanes, u k i ≤ 2*K)
    (hv : ∀ j, ∀ i ∈ lanes, v j i ≤ 2*K)
    {m : Finset ℕ} (hm : m ⊆ lanes)
    (ok : check s t p n word w b (fun j => column (a j)) (fun k => column (l k))
      (fun k => column (u k)) (fun j => column (v j)) (maskFor m) = true)
    (i : ℕ) (hi : i ∈ m) :
    H + (∑ k ∈ t, w k * max (RadiusArms.x (word k) (u k) v i - G)
      (RadiusArms.y (word k) (l k) v i - G) ^ 2) +
      S * RadiusAffine.dot s a n i ≤ b + S * RadiusAffine.dot s a p i := by
  let x k := RadiusArms.x (word k) (u k) v
  let y k := RadiusArms.y (word k) (l k) v
  have arm (k) (hk : k ∈ t) :=
    RadiusArms.packed (word k) (l k) (u k) v (hl k hk) (hu k hk) hv
  obtain ⟨eq,bounds⟩ := enclosed s a hs ha b hb p n hp hn
  have ok' : test t w (column (value s a b p n)) (fun k => column (x k))
      (fun k => column (y k)) (maskFor m) = true := by
    rw [← eq,← ok]
    simp only [test,check,affine]
    refine congrArg (fun z : ℕ => Nat.beq ((affine s a b p n * column (fun _ => 1) - z) &&& maskFor m) (maskFor m)) ?_
    apply Finset.sum_congr rfl
    intro k hk
    rw [(arm k hk).1,(arm k hk).2.1]
  have h := signed t w (value s a b p n) (2^200) x y bounds
    (fun k hk j hj => ((arm k hk).2.2 j hj).1)
    (fun k hk j hj => ((arm k hk).2.2 j hj).2)
    (room t w ht hw) hm ok' i hi
  unfold value at h
  change H + (∑ k ∈ t, w k * max (x k i - G) (y k i - G) ^ 2) +
    S * RadiusAffine.dot s a n i ≤ _
  change H + (∑ k ∈ t, w k * max (x k i - G) (y k i - G) ^ 2) ≤ _ at h
  unfold H at *
  omega

end
end RadiusEndpointSign
#print axioms RadiusEndpointSign.scalar_score
