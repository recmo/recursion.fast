import PackedMaskJoint
namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Whir4Ext Lvm6.Balanced Lvm6.Balanced.PackedTable Adaptive.DensePruning
open LeanVM.Parameters Polynomial Finset Table LatePoint
open Lvm.T Lvm.Nb Lvm6.CombinedCert
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys PackedTable.projected Table.complete Plans.value

def lossOf (bad : Finset (Assignment keys)) : ℝ≥0 :=
  (bad.card : ℝ≥0) / Fintype.card (Assignment keys)

theorem loss_sum (bad : Finset (Assignment keys)) :
    lossOf bad = (∑ u : Assignment keys, if u ∈ bad then (1:ℝ≥0) else 0) /
      Fintype.card (Assignment keys) := by
  rw [lossOf,← sum_filter]
  simp

theorem plans_outside (p : Plans) (L : Log) (bad : Finset (Assignment keys))
    (h : Plans.value p L + risk L + lossOf bad < 1) :
    ∃ u : Assignment keys, u ∉ bad ∧ (∀ i, (Future.book (p (Table.complete L u) i) L).failed = false) ∧
      ∀ k, ¬ MarkedFamily (coordinates (Table.complete L u) k) ∧
        ¬ Repeats 16 (coordinates (Table.complete L u) k) := by
  rw [loss_sum] at h
  unfold Plans.value risk at h
  by_contra fail
  have pos : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [← add_div,← add_div,← sum_add_distrib,← sum_add_distrib,div_lt_iff₀ pos,one_mul] at h
  apply (not_le_of_gt h)
  have e : (∑ _ : Assignment keys, (1:ℝ≥0)) = Fintype.card (Assignment keys) := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
  refine e.ge.trans (sum_le_sum ?_)
  intro u _
  by_cases mem : u ∈ bad
  · rw [ite_eq_left mem]
    exact le_add_self
  rw [ite_eq_right mem,add_zero]
  split
  · exact le_add_self
  next hu =>
    rw [add_zero]
    apply le_of_not_gt
    intro hf
    apply fail
    exact ⟨u,mem,Plans.funds_live p _ _ hf,unmarked_table (PackedTable.projected [] (Table.complete L u)) hu⟩

end
end Packed674.Machine
