import RadiusL2Bonus

namespace RadiusL2
open Finset RadiusHistory RadiusHistory.Deletion RadiusCollect RadiusShorten
noncomputable section

def pair (price : ℝ) (c : ℕ) := if 2 ≤ c then price + bits (c.choose 2) else 0
def pairGain (price : ℝ) (n : ℕ) (y : ℝ) :=
  price*nextHit n y + ∑ h ∈ Ico 2 17, slope 2 (h+1)*tail n (h+1) y

theorem pair_bits {c : ℕ} (h : 2 ≤ c) :
    (∑ i ∈ Ico 2 c, slope 2 (i+1)) = bits (c.choose 2) := by
  induction c, h using Nat.le_induction with
  | base => simp [bits_one]
  | succ c hc ih =>
    rw [sum_Ico_succ_top hc,ih,choose_step hc]

theorem price_lower (price : ℝ) (c : ℕ) :
    price*(if 2 ≤ c then 1 else 0) +
      (∑ i ∈ Ico 2 17, slope 2 (i+1)*(if i+1 ≤ c then 1 else 0)) ≤ pair price c := by
  have sub : (Ico 2 17).filter (fun i => i+1 ≤ c) ⊆ Ico 2 c := by
    intro i hi
    simp only [mem_filter,mem_Ico] at *
    omega
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,pair]
  by_cases e : 2 ≤ c
  · rw [ite_eq_left e,← pair_bits e,ite_eq_left e]
    apply add_le_add le_rfl
    apply sum_le_sum_of_subset_of_nonneg sub
    intro i hi _
    have h : (2:ℝ) < ((i+1:ℕ):ℝ) := by exact_mod_cast (show 2 < i+1 from
      Nat.lt_succ_of_le (mem_Ico.mp hi).1)
    have d := sub_pos.mpr h
    rw [← bits_one,slope,Nat.cast_ofNat,bits_le (by norm_num) (by positivity)]
    exact (one_le_div d).mpr (by linarith)
  have f : (Ico 2 17).filter (fun i => i+1 ≤ c) = ∅ := by
    exact subset_empty.mp (sub.trans (by simp [Ico_eq_empty_of_le (le_of_not_ge e)]))
  rw [f]
  simp [e]

variable {α ι : Type} [Fintype α] {w : α → ℝ} (s : α → Finset ι)

theorem expected_pair (hw : ∀ a, 0 ≤ w a) (mass : ∑ a, w a = 1)
    (price : ℝ) (j : ι) (n : ℕ) :
    pairGain price n (avg w (flag s j)) ≤
      iid w n (fun xs => pair price (Deletion.count (xs.map s) j)) := by
  let S := sample hw mass n
  have e (i : ℕ) : avg S.weights (fun a => late s j i (S.path a)) =
      tail n i (avg w (flag s j)) :=
    (S.law (late s j i)).trans (tail_eq s mass j n i)
  rw [← S.law]
  apply le_trans (b := avg S.weights (fun a =>
    price*late s j 2 (S.path a) +
      ∑ i ∈ Ico 2 17, slope 2 (i+1)*late s j (i+1) (S.path a)))
  · rw [avg_add,Law.avg_mul,e,tail_two,avg_sum S.weights (Ico 2 17)
      (fun i a => slope 2 (i+1)*late s j (i+1) (S.path a))]
    simp only [Law.avg_mul,e,pairGain,le_refl]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (price_lower price _) (S.nn a)

end
end RadiusL2
#print axioms RadiusL2.expected_pair
