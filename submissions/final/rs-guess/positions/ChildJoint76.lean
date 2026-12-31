import ChildCharge76
import ChildSimulation76
import ExtractOpening76Choice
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

open _root_.Trial.Entry.Opening.Trace
open Machine (selectTest chooseTest Dispatch schedule)
variable {L : Log} {q : ByteArray}
theorem unchained_skip (f : Dispatch) (h : ¬ Route.Chain L q) (a : Digest) :
    (schedule (Route.dispatch f)).issue L q a = .done false := by
  change (selectTest (Route.dispatch f) L q).run a = _
  unfold selectTest chooseTest
  split_ifs with hq ex
  · have eq := ex.choose_spec
    simp only [Route.dispatch,ite_eq_right h] at eq
    rw [eq]; rfl
  · rfl
  · rfl

theorem unchained_plans (e : Events) (ne : L ≠ []) (h : ¬ Route.Chain L q) (long : 32 ≤ q.size) :
    ∑ d : Digest, Plans.value (plans e) (L ++ [(q,d)]) = Plans.value (plans e) L * 2^256 := by
  have hk : q ∉ keys := fun hk => by have := key_length hk; omega
  have step (u : Assignment keys) : ∑ d : Digest, Plans.funds (plans e) u (L ++ [(q,d)]) =
      Plans.funds (plans e) u L * 2^256 := by
    unfold Plans.funds
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro i _
    exact merkle_plan _ (unchained_skip (issue e u i) h) ne
  unfold Plans.value
  simp only [complete_other L _ _ hk]
  rw [← sum_div,sum_comm]
  simp only [step,← sum_mul,mul_div_right_comm]


attribute [local irreducible] plans Plans.value bindingCost risk14
variable [ChildForest76.CheckedSpec]
theorem terminal_separate (e : Events) {retro : Log → Prop} (hr : RetroLaw retro) :
    ChildForest76.TerminalSeparate (potential (Plans.value (plans e)) (bindingCost retro)) := by
    intro L q hl hb hs hf active
    have ne : L ≠ [] := by rintro rfl; exact active (ChildForest76.quiet_first q)
    have long : 32 ≤ q.size := le_of_not_gt (fun h => active (ChildForest76.quiet_short L q h))
    have noChain : ¬ Route.Chain L q := fun h => active (ChildForest76.quiet_terminal hb h)
    have none : classify q = none := by
      by_contra h
      exact active (ChildForest76.quiet_odd L q (by rcases merkle_size h with t|t|t <;> rw [t] <;> decide))

    have hc : bindingCost retro L < 1 := lt_of_le_of_lt le_add_self hs
    have mean : ∑ d : Digest, risk14 (L ++ [(q,d)]) = risk14 L * 2^256 := by
      rw [← step L q hf,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
    have flat : ∑ _ : Digest, (3 / 2^528 : ℝ≥0) = (3 / 2^528 : ℝ≥0) * 2^256 := by
      rw [sum_const,card_univ,fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    apply le_trans (b := ∑ d : Digest, (Plans.value (plans e) (L ++ [(q,d)]) +
      risk14 (L ++ [(q,d)]) + 3 / 2^528 + bindingCost retro (L ++ [(q,d)])))
    · apply sum_le_sum
      intro d _
      unfold clean
      split
      · exact zero_le
      · simp [potential,withDomain]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,mean,flat]
    rw [unchained_plans e ne noChain long]
    have cost := binding_step hr hl hb hc hf
    rw [jointUnits_none L none,Nat.cast_zero,zero_mul,add_zero] at cost
    rw [potential,withDomain,ite_eq_right ne,ite_eq_right ne,add_mul,add_mul,add_mul]
    exact add_le_add le_rfl cost
theorem combined_law (price : ListPrice) (e : Events) :
    MaskLaw (ChildForest76.combined (total e)) :=
  ChildForest76.combine (priced price e) (terminal_separate e (retro_law _))

theorem secure_both (price : ListPrice) (e : Events)
    {R : Digest → Wit → Prop} {V : Digest → Proof → OProg Bool}
    {E : Digest → Proof → Log → Option Wit} {qV : Nat}
    (cap : ∀ H c π, ((V c π).queries H).length ≤ qV)
    (extract : ∀ L c π, L.length ≤ logCap → ¬ BadOff L → ¬ FullBad L →
      μI_inner4 L < 1 → ChildForest76.jointPotential L < 1 → (L ≠ [] → Many e L) →
      (V c π).runLog L = some true → ∃ w, E c π L = some w ∧ R c w) :
    KS R V E ((2 : ℝ≥0)⁻¹ ^ 128) qV := by
  refine variable_ks (Machine.load_budget (off := _root_.Trial.Entry.Opening.Trace.Late.Bad) small) (combined_law price e) cap ?_
  intro L c π len no low acc
  obtain ⟨legacy,late⟩ := not_or.mp no
  obtain ⟨clean,both,inner⟩ := Machine.joint_small low
  have child : ChildForest76.jointPotential L < 1 := lt_of_le_of_lt le_add_self both
  exact extract L c π len legacy clean inner child (fun ne => many ne len late (by
    unfold Machine.joint at low ⊢
    rw [ite_eq_right clean] at low ⊢
    exact lt_of_le_of_lt (add_le_add le_self_add le_rfl) low)) acc

end
end Packed674.Opening76Domain
