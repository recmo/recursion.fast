import RadiusL2Star

namespace RadiusL2
open Finset RadiusHistory RadiusHistory.Deletion RadiusShorten
noncomputable section

def Stable (n : ℕ) (rate : ℝ) (f : ℕ → ℝ) :=
  ∀ c d : ℕ, d ≤ c → c ≤ n → f c - f d ≤ rate*((c:ℝ)-d)

theorem Stable.max {n : ℕ} {r : ℝ} {f g : ℕ → ℝ}
    (hf : Stable n r f) (hg : Stable n r g) :
    Stable n r (fun i => max (f i) (g i)) := by
  intro c d h hc
  apply sub_le_iff_le_add.mpr
  apply max_le
  · exact (sub_le_iff_le_add.mp (hf c d h hc)).trans (add_le_add le_rfl (le_max_left _ _))
  exact (sub_le_iff_le_add.mp (hg c d h hc)).trans (add_le_add le_rfl (le_max_right _ _))

theorem Stable.pair {n : ℕ} {r price : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ price)
    (bound : price + bits (n.choose 2) ≤ r) : Stable n r (pair price) := by
  have box (c : ℕ) (hc : c ≤ n) : RadiusL2.pair price c ∈ Set.Icc (0:ℝ) r := by
    unfold RadiusL2.pair
    split
    · rename_i h
      have pos : (1:ℝ) ≤ c.choose 2 := by exact_mod_cast Nat.choose_pos h
      have le : (c.choose 2:ℝ) ≤ n.choose 2 := by exact_mod_cast Nat.choose_le_choose 2 hc
      have cp := lt_of_lt_of_le zero_lt_one pos
      exact ⟨add_nonneg hp (bits_one ▸ (bits_le zero_lt_one cp).mpr pos),
        (add_le_add le_rfl ((bits_le cp (cp.trans_le le)).mpr le)).trans bound⟩
    exact ⟨le_rfl,hr⟩
  intro c d h hc
  rcases h.eq_or_lt with e|e
  · simp [e]
  have gap : (1:ℝ) ≤ (c:ℝ)-d := by
    exact le_sub_iff_add_le.mpr (by exact_mod_cast (show 1+d ≤ c by omega))
  linarith only [(box c hc).2,(box d (h.trans hc)).1,mul_le_mul_of_nonneg_left gap hr]

theorem Stable.star {n : ℕ} {r a b : ℝ} (hr : 0 ≤ r) (slope : a ≤ r)
    (endpt : 2*a+b ≤ r) : Stable n r (star a b) := by
  intro c d h _
  have gap : (d:ℝ) ≤ c := by exact_mod_cast h
  unfold RadiusL2.star
  by_cases e : 2 ≤ d
  · rw [ite_eq_left (e.trans h),ite_eq_left e]
    linarith only [mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr gap)]
  rw [ite_eq_right e]
  split
  · rename_i f
    have d1 : (d:ℝ) ≤ 1 := by exact_mod_cast (show d ≤ 1 by omega)
    have c2 : (2:ℝ) ≤ c := by exact_mod_cast f
    linarith only [endpt,mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr c2),
      mul_le_mul_of_nonneg_left d1 hr]
  exact le_trans (sub_self _).le (mul_nonneg hr (sub_nonneg.mpr gap))

variable {α ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem count_length (xs : History ι) (j : ι) : Deletion.count xs j ≤ xs.length := by
  induction xs with
  | nil => simp [Deletion.count]
  | cons a xs ih =>
    rw [Deletion.count,List.length_cons]
    split <;> omega

def pay (f : ι → ℕ → ℝ) (xs : History ι) := ∑ j, f j (Deletion.count xs j)

theorem repair (s : α → Finset ι) (size : ∀ a, (s a).card = 590)
    {r : ℝ} (hr : 0 ≤ r) (xs : List α) (f : ι → ℕ → ℝ)
    (ok : ∀ j, Stable xs.length r (f j)) :
    pay f (xs.map s) - pay f (retain s xs) ≤ r*590*(pairs xs:ℝ) := by
  have rem := mul_le_mul_of_nonneg_left (removed s size xs) hr
  rw [← mul_assoc,Nat.cast_ofNat] at rem
  apply le_trans _ rem
  unfold pay extra
  simp only [Nat.sub_zero,← sum_sub_distrib,mul_sum]
  exact sum_le_sum fun j _ => ok j _ _ ((erases s xs).count_le j)
    (by simpa using count_length (xs.map s) j)

end
end RadiusL2
#print axioms RadiusL2.repair
