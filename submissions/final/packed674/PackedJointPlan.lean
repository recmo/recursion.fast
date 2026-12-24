import PackedAverage
import PackedAccepted
import Batteries.Tactic.OpenPrivate

open private Lvm6.Balanced.PackedTable.outside from PackedCompletion

namespace Lvm6.Balanced.PackedTable
open RecursionFast Finset LatePoint Table Adaptive.DensePruning
open scoped NNReal Classical
set_option maxRecDepth 10000
attribute [local irreducible] three projected
set_option linter.constructorNameAsVariable false
theorem unmarked_table (z : Completion []) (hu : z ∉
    (three [] (markedSet 0) (markedSet 1) (markedSet 2) ∪
     three [] (repeatedSet 0) (repeatedSet 1) (repeatedSet 2))) (k : Fin 3) :
    ¬ MarkedFamily (iid k (block k z)) ∧ ¬ Repeats 16 (iid k (block k z)) := by
  constructor
  · intro hm
    exact Lvm6.Balanced.PackedTable.outside z markedSet (fun e => hu (mem_union_left _ e)) k
      (mem_filter.mpr ⟨mem_univ _,hm⟩)
  · intro hr
    exact Lvm6.Balanced.PackedTable.outside z repeatedSet (fun e => hu (mem_union_right _ e)) k
      (mem_filter.mpr ⟨mem_univ _,hr⟩)

end Lvm6.Balanced.PackedTable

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
attribute [local irreducible] keys PackedTable.projected Table.complete Future.average

def coordinates (u : Assignment keys) (k : Fin 3) : Position k → Word :=
  iid k (block k (PackedTable.projected [] u))

set_option linter.constructorNameAsVariable false in
theorem common_table (p : Future.Family) (L : Log)
    (h : Future.average p L + risk L < 1) :
    ∃ u : Assignment keys, (Future.book (p (Table.complete L u)) L).failed = false ∧
      ∀ k, ¬ MarkedFamily (coordinates (Table.complete L u) k) ∧
        ¬ Repeats 16 (coordinates (Table.complete L u) k) := by
  unfold Future.average risk at h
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
    exact ⟨u,Future.total_live _ hf,unmarked_table (PackedTable.projected [] (Table.complete L u)) hu⟩

attribute [local irreducible] risk
def JointRecovery (terminal : XIR) (p : Future.Family) (vk : Digest) : Prop :=
  ∀ L c pi (u : Assignment keys),
    LiveTranscript (Future.book (p (Table.complete L u))) L vk c pi →
    (∀ k, ¬ MarkedFamily (coordinates (Table.complete L u) k) ∧
      ¬ Repeats 16 (coordinates (Table.complete L u) k)) →
    ∃ w, Rel (accV succinct vk) c w ∧
      (InDomFinal c pi L →
        decodeWit (semXIR (extractorInput c pi L).toArray terminal
          (initStFinal (extractorInput c pi L))).o.toList = some w)

theorem JointRecovery.extract {terminal : XIR} {p : Future.Family} {vk : Digest}
    (h : JointRecovery terminal p vk) :
    TerminalExtraction terminal (withDomain risk (Future.average p)) vk := by
  intro L c pi hl hb hf hs hS hB flag hv
  have front := Front.accepted hv
  have ne : L ≠ [] := by
    obtain ⟨_,_,_,_,_,_,_,_,hm,_⟩ := front.start
    intro he
    rw [he] at hm
    cases hm
  rw [withDomain,ite_eq_right ne] at hs
  refine Exists.elim (common_table p L hs) ?_
  rintro u ⟨live,good⟩
  have hu : (L.map Prod.fst).Nodup := by
    by_contra e
    exact hf (.inl e)
  exact h L c pi u ⟨hl,hb,hf,hu,live,front,⟨hS,hB,flag⟩,
    coordinates (Table.complete L u),fun k => (good k).2,fun k => (good k).1,
    fun l k hk => logged_coordinate l k hk L u,
    fun k => packed_list (good k).1 (good k).2⟩ good

theorem certificate_of_family (setup : Fin 3 → XIR) (finish : XIR)
    (hs : ∀ i, SafeStage (setup i)) (ho : ∀ i, hasOut (setup i) = false)
    (hf : SafeStage finish) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (setup 0) + sizeIR (setup 1) + sizeIR (setup 2) + sizeIR finish ≤ 622408)
    (hc : ∀ t, cost (setup 0) t + cost (setup 1) t + cost (setup 2) t +
      cost finish t ≤ 250000000000000 + 309*t)
    (p : Digest → Future.Family) (sep : ∀ vk u, Future.Separate (p vk u))
    (recover : ∀ vk, JointRecovery (indexed (ingest setup) finish) (p vk) vk) :
    CertificateR XB.declared6B (candidate (indexed (ingest setup) finish)) :=
  certificate_of_probe setup finish hs ho hf hout hz hc
    (fun vk => Future.average (p vk))
    (fun vk => Future.averaged_law (p vk) (sep vk))
    (fun vk => (recover vk).extract)

end
end Packed674.Machine
