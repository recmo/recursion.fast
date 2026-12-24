import PackedJointCharge
import PackedExtCandidate

namespace Packed674.Machine
open RecursionFast Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced.PackedTable Lvm6.Balanced.Table Finset Binding
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys maskLimit risk

variable {L : Log} {q : ByteArray}

theorem merkle_size (h : classify q ≠ none) : q.size = 69 ∨ q.size = 261 := by
  obtain ⟨⟨b,t,d,j,w⟩,eq⟩ := Option.ne_none_iff_exists'.mp h
  exact (classify_bounds eq).2.2.2.2

theorem merkle_quiet (L : Log) (h : classify q ≠ none) : Quiet L q := by
  intro _ _
  apply not_isNode4_of_qTag1
  rcases merkle_size h with e|e <;> rw [qTag,e] <;> decide

theorem merkle_skip (f : Dispatch) (L : Log) (h : classify q ≠ none) (a : Digest) :
    (schedule (demands f)).issue L q a = .done false := by
  change (selectTest (demands f) L q).run a = _
  unfold selectTest chooseTest
  split_ifs with hq ex
  · have eq := ex.choose_spec
    rw [demands,ite_eq_left (merkle_size h)] at eq
    rw [eq]; rfl
  · rfl
  · rfl

theorem merkle_plan (p : Future.Plan) (skip : ∀ a, p.issue L q a = .done false) (ne : L ≠ []) :
    ∑ d : Digest, Future.capital p (L ++ [(q,d)]) = Future.capital p L * 2^256 := by
  simp only [Future.capital,Future.track_add,ite_eq_right ne,skip,
    show ∀ x xs, Future.totalRisk (x::xs) = x.risk + Future.totalRisk xs from
      fun _ _ => by simp [Future.totalRisk],
    Future.risk,Bool.false_eq_true,ite_false,zero_add,Future.total_mean]

theorem merkle_plans (r : Policies) (ne : L ≠ []) (h : classify q ≠ none) :
    ∑ d : Digest, Plans.value (policies r) (L ++ [(q,d)]) = Plans.value (policies r) L * 2^256 := by
  have hk : q ∉ keys := by
    intro hk
    have := Future.key_length hk
    rcases merkle_size h with e|e <;> omega
  have step (u : Assignment keys) : ∑ d : Digest, Plans.funds (policies r) u (L ++ [(q,d)]) =
      Plans.funds (policies r) u L * 2^256 := by
    unfold Plans.funds
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro i _
    exact merkle_plan _ (merkle_skip ((r u i).issue i) L h) ne
  unfold Plans.value
  simp only [complete_other L _ _ hk]
  rw [← sum_div,sum_comm]
  simp only [step,← sum_mul,mul_div_right_comm]

def planDebit (L : Log) (q : ByteArray) : ℝ≥0 :=
  if L = [] then 0 else if classify q = none then (if Quiet L q then maskRate L else 0) else 0

theorem plans_step (r : Policies) (hb : ¬FullBad L) (hf : q ∉ L.map Prod.fst) :
    ∑ d : Digest, Plans.value (policies r) (L ++ [(q,d)]) ≤
      (Plans.value (policies r) L + planDebit L q) * 2^256 := by
  by_cases ne : L = []
  · subst L
    simp only [List.nil_append,Plans.zero _ [(q,_)] (by simp),sum_const_zero]
    exact zero_le
  rw [planDebit,ite_eq_right ne]
  by_cases eq : classify q = none
  · rw [ite_eq_left eq]
    by_cases hq : q ∈ keys
    · have sep : ∀ u i, Future.Separate (policies r u i) :=
        plans_separate (fun u i => demands ((r u i).issue i))
      exact (Plans.reveal _ sep L q hf hq).trans (mul_le_mul_of_nonneg_right le_self_add zero_le)
    · exact Plans.outside _ ne hb hq
  · rw [ite_eq_right eq,add_zero,merkle_plans r ne eq]

end
end Packed674.Machine
