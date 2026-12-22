import PackedMaskBook

namespace Packed674.Machine
open RecursionFast Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced.PackedTable Lvm6.Balanced.Table Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 8000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys maskLimit risk

theorem Plans.zero (p : Plans) (L : Log) (short : L.length ≤ 1) : Plans.value p L = 0 := by
  have empty (b : Future.Plan) : Future.track b L = [] := by
    cases L with
    | nil => simp [Future.track,List.reverseRecOn]
    | cons hd tl =>
      cases tl with
      | nil => simpa using Future.track_add b [] hd.1 hd.2
      | cons => simp at short
  unfold Plans.value
  rw [sum_eq_zero,zero_div]
  intro u _
  unfold Plans.funds
  exact sum_eq_zero fun i _ => by simp only [Future.capital,empty,Future.totalRisk,List.map_nil,List.sum_nil]

theorem Plans.law (p : Plans) (sep : ∀ u i, Future.Separate (p u i)) :
    MaskLaw (withDomain risk (Plans.value p)) where
  empty := by rw [withDomain,ite_eq_left rfl,Plans.zero p _ (by simp),zero_add]
  step := by
    intro L q hl hb hs hf
    have hr : ∑ d : Digest, risk (L ++ [(q,d)]) = risk L * 2^256 := by
      rw [← risk_step L q hf,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
    apply le_trans (b := ∑ d : Digest, (Plans.value p (L ++ [(q,d)]) + risk (L ++ [(q,d)])))
    · apply sum_le_sum
      intro d _
      unfold clean
      split
      · exact zero_le
      · simp [withDomain]
    rw [sum_add_distrib,hr]
    by_cases hn : L = []
    · subst L
      simp only [List.nil_append,withDomain,Plans.zero p [] (by simp),ite_true,quiet_first,zero_add,
        Plans.zero p [(q,_)] (by simp),sum_const_zero]
      exact mul_le_mul_of_nonneg_right (initial_fits.trans (mask_min [])) zero_le
    · rw [withDomain,ite_eq_right hn,add_right_comm,add_mul _ (risk L)]
      refine add_le_add ?_ le_rfl
      by_cases hq : q ∈ keys
      · exact (Plans.reveal p sep L q hf hq).trans (mul_le_mul_of_nonneg_right le_self_add zero_le)
      · exact Plans.outside p hn hb hq

end
end Packed674.Machine
