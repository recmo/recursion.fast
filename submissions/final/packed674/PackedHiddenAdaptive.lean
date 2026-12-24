import PackedHiddenTail
import PackedHiddenExchange

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced
open Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open PackedTable Table LatePoint Layer
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
attribute [local irreducible] keys PackedTable.projected

open HiddenCount (Domain)

def hiddenAdaptiveBad (k : Fin 3) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : Domain → E2[X]) (L : Log) : Finset Domain :=
  univ.filter fun u => 4 < (P u).natDegree ∧ (P u).natDegree ≤ Recovery.degree k ∧
    u ∈ hiddenBad k pre root cs (P u) L

theorem hidden_adaptive_tail (k : Fin 3) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : Domain → E2[X]) (L : Log) (hc : cs.size = 4)
    (stable : ∀ u v, (∀ l : Fin 3, l ≠ k →
        coordinates (Table.complete L u) l = coordinates (Table.complete L v) l) → P u = P v) :
    (hiddenAdaptiveBad k pre root cs P L).card * 2^(24*(Future.slack (tree k)+1)) ≤
      Fintype.card Domain := by
  let B (u : Domain) := if 4 < (P u).natDegree ∧ (P u).natDegree ≤ Recovery.degree k
    then hiddenBad k pre root cs (P u) L else ∅
  refine HiddenCount.conditional (HiddenCount.exchange k) (HiddenCount.twice k) _ B _ ?_ ?_
  · intro u
    unfold B
    split
    next h => exact hidden_tail k pre root cs _ L hc h.2 h.1
    next => simp
  · intro u hu v
    obtain ⟨lo,hi,bad⟩ := (mem_filter.mp hu).2
    have e := stable (HiddenCount.exchange k u v) u (HiddenCount.elsewhere k L u v)
    unfold B
    rw [e,ite_eq_left ⟨lo,hi⟩,hiddenBad,mem_filter,HiddenCount.here]
    exact ⟨mem_univ _,(mem_filter.mp bad).2⟩

end
end Packed674.Machine
