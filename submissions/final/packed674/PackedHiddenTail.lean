import PackedHiddenCount
import PackedHiddenRow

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

-- A hidden point has no logged digest, so completion leaves its coordinate unchanged.
theorem hidden_coordinate (k : Fin 3) (L : Log) (u : Assignment keys) (i : Position k)
    (miss : ((tree k).point i.val).runLog L = none) :
    coordinates (Table.complete L u) k i = coordinates u k i := by
  apply BitVec.eq_of_toNat_eq
  rw [coordinates,coordinates,iid_apply,iid_apply,block_projected,block_projected]
  rw [Layer.point,Layer.request_eq,OProg.runLog] at miss
  let g := (hiddenSplit k [] ((positions k).symm i)).1
  have eq : (groupKey g).val = DomainLog.request (tree k).idx (i.val / 4) := by
    change DomainLog.request k.val (i.val / 4) = _
    rw [show (tree k).idx = k.val by fin_cases k <;> decide]
  have no : answer L (groupKey g).val = none := by
    rw [eq,answer]
    cases e : L.find? (fun x => decide (x.1 = DomainLog.request (tree k).idx (i.val/4))) with
    | none => rfl
    | some x => simp [e,OProg.runLog] at miss
  have fix : Table.complete L u (groupKey g) = u (groupKey g) := by simp [Table.complete,no]
  rw [fix]

def hiddenBad (k : Fin 3) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : E2[X]) (L : Log) : Finset (Assignment keys) :=
  univ.filter fun u => Future.slack (tree k) <
    ((sites k pre root (coordinates (Table.complete L u) k) cs P).filter fun j =>
      ((tree k).point j.val).runLog L = none).card

theorem hidden_tail (k : Fin 3) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : E2[X]) (L : Log) (hc : cs.size = 4) (hd : P.natDegree ≤ Recovery.degree k)
    (hn : 4 < P.natDegree) :
    (hiddenBad k pre root cs P L).card * 2^(24*(Future.slack (tree k)+1)) ≤
      Fintype.card (Assignment keys) := by
  let row (i : Position k) := ((tree k).prefixRow pre root i.val).getD .empty
  let S (i : Position k) := univ.filter fun z : Coordinate =>
    RowFold.result (BitVec.ofFin z) cs (row i) = P.eval (embed (BitVec.ofFin z))
  let b := Future.slack (tree k)+1
  let A := univ.filter fun x : Position k → Coordinate => b ≤ (univ.filter fun i => x i ∈ S i).card
  have hs : ∀ i, (S i).card ≤ 2^17 := fun i =>
    (row_agreement_bound cs hc P hn (row i)).trans (hd.trans (by fin_cases k <;> decide))
  refine HiddenCount.lift k _ A _ (HiddenCount.tail k S b hs A (fun _ hx => (mem_filter.mp hx).2)) ?_
  intro u hu
  refine mem_filter.mpr ⟨mem_univ _,(Nat.succ_le_of_lt (mem_filter.mp hu).2).trans ?_⟩
  apply card_le_card
  intro i hi
  obtain ⟨site,miss⟩ := mem_filter.mp hi
  obtain ⟨v,hv,hit⟩ := (mem_filter.mp site).2
  rw [hidden_coordinate k L u i miss] at hit
  refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  simpa only [row,hv,Option.getD_some] using hit

end
end Packed674.Machine
