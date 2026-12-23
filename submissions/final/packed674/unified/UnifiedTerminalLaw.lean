import UnifiedCharge
import PackedBundle0362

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
attribute [local irreducible] keys maskLimit risk

variable {L : Log} {q : ByteArray}

theorem unchained_skip (f : Dispatch) (h : ¬ Chain L q) (a : Digest) :
    (schedule (demands f)).issue L q a = .done false := by
  change (selectTest (demands f) L q).run a = _
  unfold selectTest chooseTest
  split_ifs with hq ex
  · have eq := ex.choose_spec
    simp only [demands,ite_eq_right h,ite_self] at eq
    rw [eq]; rfl
  · rfl
  · rfl

theorem unchained_plans (r : Policies) (ne : L ≠ []) (h : ¬ Chain L q) (long : 32 ≤ q.size) :
    ∑ d : Digest, Plans.value (policies r) (L ++ [(q,d)]) = Plans.value (policies r) L * 2^256 := by
  have hk : q ∉ keys := fun hk => by have := Future.key_length hk; omega
  have step (u : Assignment keys) : ∑ d : Digest, Plans.funds (policies r) u (L ++ [(q,d)]) =
      Plans.funds (policies r) u L * 2^256 := by
    unfold Plans.funds
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro i _
    exact merkle_plan _ (unchained_skip ((r u i).issue i) h) ne
  unfold Plans.value
  simp only [complete_other L _ _ hk]
  rw [← sum_div,sum_comm]
  simp only [step,← sum_mul,mul_div_right_comm]

attribute [local irreducible] policies packedPolicies Plans.value bindingCost

theorem terminal_separate (extra : Chain.Extras) {retro : Log → Prop} (hr : RetroLaw retro) :
    FiatShamir.TerminalSeparate (jointPotential extra (bindingCost retro)) := by
    intro L q hl hb hs hf active
    have ne : L ≠ [] := by rintro rfl; exact active (FiatShamir.quiet_first q)
    have long : 32 ≤ q.size := le_of_not_gt (fun h => active (FiatShamir.quiet_short L q h))
    have noChain : ¬ Chain L q := fun h => active (FiatShamir.quiet_terminal hb h)
    have none : classify q = none := by
      by_contra h
      apply active
      apply FiatShamir.quiet_odd
      rcases merkle_size h with e|e <;> rw [e]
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
    rw [unchained_plans r ne noChain long]
    have cost := binding_step hr hl hb hc hf
    rw [jointUnits_none L none,Nat.cast_zero,zero_mul,add_zero] at cost
    rw [jointPotential,withDomain,ite_eq_right ne,ite_eq_right ne,add_mul,add_mul,add_mul]
    exact add_le_add le_rfl cost

theorem unifiedLaw (extra : Chain.Extras) {retro : Log → Prop} (hr : RetroLaw retro) :
    MaskLaw (FiatShamir.combined (jointPotential extra (bindingCost retro))) :=
  FiatShamir.combine (jointLaw extra retro hr) (terminal_separate extra hr)

end
end Packed674.Machine
