import OpeningTrace76Events
namespace Packed674.Opening76Domain
open RecursionFast RecursionFast.PaperTheorem Lvm Lvm.FS Lvm.Bip Lvm.T Lvm.X Lvm6 Lvm6.UnifiedPot
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open CombinedCert Lvm.Nb Finset
open Machine (clean Quiet withDomain quiet_first joint_small variable_bound LoadBudget joint_arithmetic joint_release_arithmetic)
open Opening76Bank Opening76Ledger
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false
local notation "N" => ((2 : ℝ≥0)^256)
open Machine (merkle_plan)
open Lvm6.Balanced.Table
attribute [local irreducible] keys maskLimit
theorem merkle_quiet {q : ByteArray} (L : Log) (h : classify q ≠ none) : Quiet L q := by
  -- Merkle query lengths are odd, including the padded first leaf.
  intro _ _ node
  obtain ⟨r,_,read,_,even⟩ := isNode4_query_even node
  rw [List.getElem?_append_right le_rfl,Nat.sub_self] at read
  simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at read
  rw [← read.1] at even
  rcases merkle_size h with e|e|e <;> rw [e] at even <;> omega

def planDebit (L : Log) (q : ByteArray) : ℝ≥0 :=
  if L = [] then 0 else if classify q = none then (if Quiet L q then maskRate L else 0) else 0

def planDebitMc (L : Log) (q : ByteArray) : ℝ≥0 :=
  if L = [] then 0 else if classify q = none then (if Quiet L q then maskRate L + logExcess L else 0) else 0


structure Budget (p : Log → ℝ≥0) : Prop where
  empty : p [] = 0
  step : ∀ {L : Log} {q : ByteArray}, ¬FullBad L → q ∉ L.map Prod.fst →
    ∑ d : Digest, p (L ++ [(q,d)]) ≤ (p L + planDebitMc L q) * 2^256

variable (e : Events) {L : Log} {q : ByteArray}
theorem merkle_plans (ne : L ≠ []) (h : classify q ≠ none) :
    ∑ d : Digest, Plans.value (plans e) (L ++ [(q,d)]) = Plans.value (plans e) L * 2^256 := by
  have hk : q ∉ keys := by
    intro hk
    have := key_length hk
    have := (merkle_size h).gt_request
    omega
  have step (u : Assignment keys) : ∑ d : Digest, Plans.funds (plans e) u (L ++ [(q,d)]) =
      Plans.funds (plans e) u L * 2^256 := by
    unfold Plans.funds
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro i _
    exact merkle_plan _ (merkle_skip e u i L q h) ne
  unfold Plans.value
  simp only [complete_other L _ _ hk]
  rw [← sum_div,sum_comm]
  simp only [step,← sum_mul,mul_div_right_comm]

theorem plans_step_mc
    (hb : ¬FullBad L) (hf : q ∉ L.map Prod.fst) :
    ∑ d : Digest, Plans.value (plans e) (L ++ [(q,d)]) ≤
      (Plans.value (plans e) L + planDebitMc L q) * 2^256 := by
  by_cases ne : L = []
  · subst L
    simp only [List.nil_append,Plans.zero _ [(q,_)] (by simp),sum_const_zero]
    exact zero_le
  rw [planDebitMc,ite_eq_right ne]
  by_cases eq : classify q = none
  · rw [ite_eq_left eq]
    by_cases hq : q ∈ keys
    · have sep : ∀ u i, Separate (plans e u i) :=
        plans_separate e
      exact (Plans.reveal _ sep L q hf hq).trans (mul_le_mul_of_nonneg_right le_self_add zero_le)
    · exact Plans.outside_with _ (fun u => excess_le e u L q) ne hb hq
  · rw [ite_eq_right eq,add_zero,merkle_plans e ne eq]

theorem budget : Budget (Plans.value (plans e)) where
  empty := Plans.zero _ _ (by simp)
  step hb hf := plans_step_mc e hb hf

end
end Packed674.Opening76Domain
