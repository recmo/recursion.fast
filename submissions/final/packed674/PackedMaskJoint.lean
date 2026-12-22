import PackedMaskLaw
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

set_option linter.constructorNameAsVariable false in
theorem all_plans (p : Plans) (L : Log)
    (h : Plans.value p L + risk L < 1) :
    ∃ u : Assignment keys, (∀ i, (Future.book (p (Table.complete L u) i) L).failed = false) ∧
      ∀ k, ¬ MarkedFamily (coordinates (Table.complete L u) k) ∧
        ¬ Repeats 16 (coordinates (Table.complete L u) k) := by
  unfold Plans.value risk at h
  by_contra fail
  have pos : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [← add_div,← sum_add_distrib,div_lt_iff₀ pos,one_mul] at h
  apply (not_le_of_gt h)
  have e : (∑ _ : Assignment keys, (1:ℝ≥0)) = Fintype.card (Assignment keys) := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
  refine e.ge.trans (sum_le_sum ?_)
  intro u _
  split
  · exact le_add_self
  next hu =>
    rw [add_zero]
    apply le_of_not_gt
    intro hf
    apply fail
    exact ⟨u,Plans.funds_live p _ _ hf,unmarked_table (PackedTable.projected [] (Table.complete L u)) hu⟩

attribute [local irreducible] risk
def MaskRecovery (off : Log → Prop) (terminal : XIR) (p : Plans) (vk : Digest) : Prop :=
  ∀ L c pi (u : Assignment keys),
    ¬off L → (∀ i, LiveTranscript (Future.book (p (Table.complete L u) i)) L vk c pi) →
    (∀ k, ¬ MarkedFamily (coordinates (Table.complete L u) k) ∧
      ¬ Repeats 16 (coordinates (Table.complete L u) k)) →
    ∃ w, Rel (accV succinct vk) c w ∧
      (InDomFinal c pi L →
        decodeWit (semXIR (extractorInput c pi L).toArray terminal
          (initStFinal (extractorInput c pi L))).o.toList = some w)

theorem MaskRecovery.extract {off : Log → Prop} {terminal : XIR} {p : Plans} {vk : Digest}
    (h : MaskRecovery off terminal p vk) :
    MaskExtraction (fun L => BadOff L ∨ off L) terminal (withDomain risk (Plans.value p)) vk := by
  intro L c pi hl hb hf hs hS hB flag _guard hv
  have front := Front.accepted hv
  have ne : L ≠ [] := by
    obtain ⟨_,_,_,_,_,_,_,_,hm,_⟩ := front.start
    intro he
    rw [he] at hm
    cases hm
  rw [withDomain,ite_eq_right ne] at hs
  refine Exists.elim (all_plans p L hs) ?_
  rintro u ⟨live,good⟩
  have hu : (L.map Prod.fst).Nodup := by
    by_contra e
    exact hf (.inl e)
  exact h L c pi u (fun bad => hb (.inr bad)) (fun i => ⟨hl,(fun bad => hb (.inl bad)),hf,hu,live i,front,⟨hS,hB,flag⟩,
    coordinates (Table.complete L u),fun k => (good k).2,fun k => (good k).1,
    fun l k hk => logged_coordinate l k hk L u,
    fun k => packed_list (good k).1 (good k).2⟩) good

theorem load_budget {off : Log → Prop}
    (small : ∀ (G : OProg (Digest × Proof)) (n : Nat), (∀ H, (G.queries H).length ≤ n) → n ≤ logCap →
      prob (fun _ L => off L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 141) :
    LoadBudget (fun L => BadOff L ∨ off L) := by
  intro G n bound cap
  apply (prob_or_le (fun _ L => BadOff L) (fun _ L => off L) G []).trans
  apply (add_le_add (prob_legacy_load G n bound cap) (small G n bound cap)).trans
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ zero_le
  norm_num

end
end Packed674.Machine
