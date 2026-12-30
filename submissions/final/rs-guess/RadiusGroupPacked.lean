import RadiusGroupShift

namespace RadiusCollect
open RadiusSlotWord RadiusAffine RadiusAlign RadiusSign
noncomputable section

variable {ι κ : Type}

theorem shift_linear (s : Finset ι) (p n d a : ι → ℕ) (u : ι → ℤ)
    (shift : ∀ j ∈ s, (a j:ℤ) = u j + d j) :
    (∑ j ∈ s, ((p j:ℤ)-n j)*u j) + (∑ j ∈ s, ((p j:ℤ)-n j)*d j) =
    (∑ j ∈ s, p j*a j:ℕ) - ((∑ j ∈ s, n j*a j:ℕ):ℤ) := by
  push_cast
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j hj => by rw [shift j hj]; ring

/-- Translate one active lane back to a strictly positive integer score.
The single tick reserved in the bias pays for strictness. -/
theorem signed_lane (s : Finset ι) (t : Finset κ)
    (p n d a : ι → ℕ) (u : ι → ℤ) (w z : κ → ℕ) (r : κ → ℤ)
    (b : ℕ) (f : ℤ)
    (shift : ∀ j ∈ s, (a j:ℤ) = u j + d j)
    (arms : ∀ j ∈ t, (z j:ℤ) = r j)
    (bias : (b:ℤ)+1 = H + S*(f - ∑ j ∈ s, ((p j:ℤ)-n j)*d j))
    (ok : H + (∑ j ∈ t, w j*z j^2) + S*(∑ j ∈ s, n j*a j) ≤
      b + S*(∑ j ∈ s, p j*a j)) :
    0 < (S:ℤ)*(f + ∑ j ∈ s, ((p j:ℤ)-n j)*u j) -
      ∑ j ∈ t, (w j:ℤ)*r j^2 := by
  have sq : ((∑ j ∈ t, w j*z j^2:ℕ):ℤ) = ∑ j ∈ t, (w j:ℤ)*r j^2 := by
    push_cast
    exact Finset.sum_congr rfl fun j hj => by rw [arms j hj]
  have line := shift_linear s p n d a u shift
  have h := Int.ofNat_le.mpr ok
  simp only [Int.natCast_add,Int.natCast_mul,sq] at h
  linarith only [h,bias,congrArg (fun x : ℤ => (S:ℤ)*x) line]

theorem packed_positive (s : Finset ι) (t : Finset κ)
    (p n : ι → ℕ) (word w : κ → ℕ) (b : ℕ) (a : ι → ℕ → ℕ) (l u : κ → ℕ → ℕ) (v : ℕ → ℕ → ℕ)
    (hs : s.card ≤ 4096) (ht : t.card ≤ 4096)
    (hb : H-1 ≤ b+S*2^144 ∧ b ≤ H-1+S*2^144)
    (hp : ∀ j ∈ s, p j ≤ 2^80) (hn : ∀ j ∈ s, n j ≤ 2^80)
    (hw : ∀ k ∈ t, w k ≤ 2^63)
    (ha : ∀ j ∈ s, ∀ i ∈ lanes, a j i ≤ 2^63)
    (hl : ∀ k ∈ t, ∀ i ∈ lanes, l k i ≤ 2*K)
    (hu : ∀ k ∈ t, ∀ i ∈ lanes, u k i ≤ 2*K)
    (hv : ∀ j, ∀ i ∈ lanes, v j i ≤ 2*K)
    {m : Finset ℕ} (hm : m ⊆ lanes)
    (ok : RadiusEndpointSign.check s t p n word w b (fun j => column (a j)) (fun k => column (l k))
      (fun k => column (u k)) (fun j => column (v j)) (maskFor m) = true)
    (i : ℕ) (hi : i ∈ m)
    (d : ι → ℕ) (cols : ι → ℤ) (ticks : κ → Ticks) (count : κ → ℕ)
    (vk : ℕ → ℤ) (f : ℤ)
    (shift : ∀ j ∈ s, (a j i:ℤ) = cols j + d j)
    (lo : ∀ j ∈ t, (l j i:ℤ) = (ticks j).bot/count j + K)
    (up : ∀ j ∈ t, (u j i:ℤ) = -((-((ticks j).tip:ℤ))/count j) + K)
    (corr : ∀ j, (v j i:ℤ) = vk (j+2) + K)
    (bias : (b:ℤ)+1 = H + S*(f - ∑ j ∈ s, ((p j:ℤ)-n j)*d j)) :
    0 < (S:ℤ)*(f + ∑ j ∈ s, ((p j:ℤ)-n j)*cols j) -
      ∑ j ∈ t, (w j:ℤ)*(residualInt (ticks j) vk (count j) (word j))^2 := by
  let z := fun j => max (RadiusArms.x (word j) (u j) v i - G)
    (RadiusArms.y (word j) (l j) v i - G)
  refine signed_lane s t p n d (fun j => a j i) cols w z _ b f shift ?_ bias ?_
  · intro j hj
    exact shifted_residual (ticks j) vk (count j) (word j) (l j i) (u j i)
      (RadiusArms.lane v i) (lo j hj) (up j hj) corr (hl j hj i (hm hi)) (hu j hj i (hm hi))
      (fun q => hv q i (hm hi))
  · exact RadiusEndpointSign.scalar_score s t p n word w b a l u v hs ht hb hp hn hw
      ha hl hu hv hm ok i hi

end
end RadiusCollect
#print axioms RadiusCollect.packed_positive
