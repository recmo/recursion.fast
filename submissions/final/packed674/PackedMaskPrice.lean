import PackedMultiplicity

namespace Packed674.Machine
open RecursionFast Lvm Lvm6 Lvm6.Balanced Table PackedTable Finset
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 8000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys multi

theorem mask_pos (u : Assignment keys) : 1 ≤ maskLimit u := by
  unfold maskLimit
  split_ifs <;> decide

theorem mask_mean :
    (∑ u : Assignment keys, (maskLimit u : ℝ≥0)) ≤
      Fintype.card (Assignment keys) * (1 + 3 / 2^18 + (3 / 2^36) * 32768 : ℝ≥0) := by
  have h (u : Assignment keys) : (maskLimit u : ℝ≥0) ≤
      1 + (if multi 1 u then (1:ℝ≥0) else 0) +
        (if multi 2 u then (1:ℝ≥0) else 0) * 32768 := by
    unfold maskLimit
    split_ifs <;> norm_num
  apply (sum_le_sum (fun u _ => h u)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul,
    mul_add,mul_add,← mul_assoc]
  exact add_le_add (add_le_add le_rfl (multi_bound 1))
    (mul_le_mul_of_nonneg_right (multi_bound 2) zero_le)

def maskRate (L : Log) : ℝ≥0 :=
  (∑ u : Assignment keys, (maskLimit (Table.complete L u) : ℝ≥0) * ε4_nn) /
    Fintype.card (Assignment keys)

theorem mask_initial : maskRate [] ≤ (1895 + 1/16 : ℝ≥0) / 2^139 := by
  have pos : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  have e (u : Assignment keys) : Table.complete [] u = u := by funext i; rfl
  unfold maskRate
  simp only [e]
  rw [← sum_mul,div_le_iff₀ pos,mul_comm _ (Fintype.card (Assignment keys) : ℝ≥0)]
  apply (mul_le_mul_of_nonneg_right mask_mean zero_le).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [← NNReal.coe_le_coe]
  unfold ε4_nn
  push_cast
  norm_num [epsIBNum4_120]

theorem mask_martingale (L : Log) (q : ByteArray) (hf : q ∉ L.map Prod.fst) :
    (2^256 : ℝ≥0)⁻¹ * ∑ d : Digest, maskRate (L ++ [(q,d)]) = maskRate L := by
  unfold maskRate
  rw [← Finset.sum_div,← mul_div_assoc]
  by_cases h : q ∈ keys
  · have fresh : answer L q = none := by
      apply List.find?_eq_none.mpr
      intro e he hm
      exact hf (List.mem_map.mpr ⟨e,he,of_decide_eq_true hm⟩)
    have eq (d : Digest) (u : Assignment keys) :
        Table.complete (L ++ [(q,d)]) u = Table.complete L (Function.update u ⟨q,h⟩ d) :=
      complete_fresh L u ⟨q,h⟩ d fresh
    simp only [eq]
    rw [swap_average (D := keys) ⟨q,h⟩ (fun u => (maskLimit (Table.complete L u) : ℝ≥0) * ε4_nn)]
  · simp only [complete_other L _ _ h,avg_const]

theorem mask_min (L : Log) : ε4_nn ≤ maskRate L := by
  have pos : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [maskRate,le_div_iff₀ pos,mul_comm]
  apply le_trans (b := ∑ _u : Assignment keys, ε4_nn)
  · rw [sum_const,card_univ,nsmul_eq_mul]
  · exact sum_le_sum fun u _ => le_mul_of_one_le_left zero_le (by exact_mod_cast mask_pos _)

end
end Packed674.Machine
