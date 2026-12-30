import RadiusGroupResidual

namespace RadiusCollect
open RadiusHistory RadiusShorten.Grouped Finset
noncomputable section

variable (d : Data) (ok : Admissible d)
include ok

theorem one_mono : Monotone d.one := by
  intro i j h
  exact sub_le_sub_left (pow_le_pow_of_le_one (sub_nonneg.mpr ok.2.1)
    (sub_le_self _ ok.1) h) _

theorem two_mono : Monotone d.two := by
  apply monotone_nat_of_le_succ
  intro n
  rw [two_step]
  linarith only [mul_le_mul_of_nonneg_left (tails d ok n).2.1 ok.1]

def rate (d : Data) := d.y/(1-d.y)

theorem one_factor (j : ℕ) :
    rate d * (1-d.one (j+1)) ≤ d.y*(1-d.y)^j := by
  simp only [Data.one,rate,sub_sub_cancel,pow_succ]
  rcases ok.2.1.eq_or_lt with h|h
  · rw [h]; simp
  · have := sub_pos.mpr h
    exact le_of_eq (by field_simp)

theorem two_factor (j : ℕ) :
    rate d * (1-d.two (j+2)) ≤ d.y*(1-d.y)^j*(1+(j+1:ℝ)*d.y) := by
  rcases ok.2.1.eq_or_lt with h|h
  · unfold rate
    rw [h]; simp; positivity
  · have := sub_pos.mpr h
    simp only [Data.two,Data.one,rate,Nat.succ_sub_one,Nat.cast_add,
      Nat.cast_ofNat,pow_succ]
    exact le_of_eq (by field_simp; ring)

theorem history_sum {κ : Type} [Fintype κ] (u : κ → ℝ) (c : ℝ)
    (bound : ∀ i, 0 ≤ u i ∧ (u i = 0 ∨ c ≤ u i)) {a : ℝ}
    (factor : rate d * (1-c) ≤ a) :
    ∑ i, rate d * spread (u i) ≤ a * ∑ i, u i := by
  have pos := div_nonneg ok.1 (sub_nonneg.mpr ok.2.1)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  obtain ⟨hu,h|h⟩ := bound i
  · simp [h,spread]
  · rw [spread,mul_comm (u i),← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) pos).trans factor) hu

theorem one_history (j r : ℕ) :
    (∑ i : Fin r, rate d * spread (d.one (j+1+i.val))) ≤
      d.y*(1-d.y)^j * ∑ i : Fin r, d.one (j+1+i.val) := by
  refine history_sum d ok _ _ (fun i => ?_) (one_factor d ok j)
  exact ⟨(tails d ok _).1.trans (tails d ok _).2.1,
    Or.inr (one_mono d ok (Nat.le_add_right _ _))⟩

theorem two_history (j r : ℕ) :
    (∑ i : Fin r, rate d * spread (d.two (j+1+i.val))) ≤
      d.y*(1-d.y)^(j-1)*(1+((j-1:ℕ)+1:ℝ)*d.y) * ∑ i : Fin r, d.two (j+1+i.val) := by
  refine history_sum d ok _ _ (fun i => ⟨(tails d ok _).1,?_⟩) (two_factor d ok (j-1))
  by_cases h : j+1+i.val = 1
  · left
    rw [h]
    simp [Data.two,Data.one]
  · exact Or.inr (two_mono d ok (by omega))

end
end RadiusCollect
#print axioms RadiusCollect.two_history
