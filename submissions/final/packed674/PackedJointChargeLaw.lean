import PackedJointChargeStep
import PackedJointChargePlans
import PackedJointExtractPlan

namespace Packed674.Machine
open RecursionFast Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced.PackedTable Lvm6.Balanced.Table Finset Binding
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys maskLimit risk policies packedPolicies Plans.value bindingCost

theorem joint_debit (L : Log) (q : ByteArray) :
    planDebit L q + risk L + 3 / 2^528 + (jointUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 ≤
      (if L = [] then 0 else risk L) + (if L = [] then 0 else 3 / 2^528) +
      (if Quiet L q then maskRate L else 0) := by
  have cap := jointUnits_le L q
  by_cases ne : L = []
  · subst L
    rw [ite_eq_left rfl] at cap
    simp only [planDebit,ite_true,quiet_first,zero_add]
    apply le_trans _ (mask_min [])
    apply le_trans (add_le_add (add_le_add risk_initial le_rfl)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) zero_le))
    rw [← NNReal.coe_le_coe]
    unfold ε4_nn
    norm_num [Inner4Ary.epsIBNum4_120]
  rw [ite_eq_right ne] at cap
  simp only [planDebit,ite_eq_right ne]
  by_cases eq : classify q = none
  · rw [ite_eq_left eq,jointUnits_none L eq,Nat.cast_zero,zero_mul,add_zero]
    exact le_of_eq (by ac_rfl)
  · rw [ite_eq_right eq,zero_add,ite_eq_left (merkle_quiet L eq)]
    refine add_le_add le_rfl (le_trans ?_ (mask_min L))
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) zero_le)
    rw [← NNReal.coe_le_coe]
    unfold ε4_nn
    norm_num [Inner4Ary.epsIBNum4_120]

theorem joint_arithmetic (p x y a b r c z u m : ℝ≥0) (h : x + y + a + b ≤ r + c + m) :
    (p + x) * z + y * z + a * z + (u + b) * z ≤ (p + r + c + u + m) * z := by
  have h' := mul_le_mul_of_nonneg_right (add_le_add (le_refl (p+u)) h) (show 0 ≤ z from zero_le)
  convert h' using 1 <;> ring

theorem jointLaw (extra : Chain.Extras) (retro : Log → Prop) (hr : RetroLaw retro) :
    MaskLaw (jointPotential extra (bindingCost retro)) where
  empty := by
    rw [jointPotential,withDomain,Plans.zero _ _ (by simp),bindingCost]
    simp [ragNot_badTop28_nil,hr.empty,ragSumHMchg_nil]
  step := by
    intro L q hl hb hs hf
    let r := packedPolicies extra
    have hc : bindingCost retro L < 1 := lt_of_le_of_lt le_add_self hs
    have mean : ∑ d : Digest, risk (L ++ [(q,d)]) = risk L * 2^256 := by
      rw [← risk_step L q hf,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
    have flat : ∑ _ : Digest, (3 / 2^528 : ℝ≥0) = (3 / 2^528 : ℝ≥0) * 2^256 := by
      rw [sum_const,card_univ,fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    apply le_trans (b := ∑ d : Digest, (Plans.value (policies r) (L ++ [(q,d)]) +
      risk (L ++ [(q,d)]) + 3 / 2^528 + bindingCost retro (L ++ [(q,d)])))
    · apply sum_le_sum
      intro d _
      unfold clean
      split
      · exact zero_le
      · simp [jointPotential,withDomain,r]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,mean,flat]
    apply le_trans (add_le_add (add_le_add (add_le_add (plans_step r hb hf) le_rfl) le_rfl)
      (binding_step hr hl hb hc hf))
    exact joint_arithmetic _ _ _ _ _ _ _ _ _ _ (joint_debit L q)

end
end Packed674.Machine
