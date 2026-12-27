import PrivateCoords

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V
open Packed674.Columns14.Internal Packed674.Columns14.Internal.Algebra Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
attribute [local irreducible] blocks

def blockValue (z : Nat → K) (d : Block) (b p : List E2) :=
  Algebra.dot (Algebra.coefficients (coords (pointOf z d) b (p.take d.width)))
    (readCell (pairAt z) d)

theorem one_group (l : Link) (ρ : FE2) (t : GroupState) (d : Block) (hd : d ∈ blocks.toList)
    (s : Stack) (pub : Nat → K) (b p : List E2) (len : d.width ≤ p.length)
    (ok : aligned l d.offset b p) :
    let next := groupStep l ρ t d
    next.2.2.2.2.toE2 = t.2.2.2.2.toE2 * Algebra.factor (bitsF 0 d.width) b (p.take d.width) ∧
    groupValue s next = groupValue s t + (t.2.1.toE2 * ρ.toE2) *
      ((l.groups.map FE2.toE2).getD t.2.2.2.1 0 -
        blockValue (Placement.view s pub) d b p) := by
  let v := (List.range' d.offset d.width).foldl (coordStep l) (t.2.2.2.2,#[1])
  have good := physical_layout.2.2.1 d hd
  simp only [correct,Bool.and_eq_true,beq_iff_eq] at good
  obtain ⟨len,delta,table⟩ := table_spec l d good.1.1 (Placement.view s pub) b p len ok t.2.2.2.2
  refine ⟨delta,?_⟩
  have h := mask_dot s pub d hd v.2 len (t.2.1*ρ) (l.groups.getD t.2.2.2.1 0) t.1 t.2.2.1
  change v.2.toList.map FE2.toE2 = _ at table
  rw [table,toE2_mul',toE2_getD] at h
  exact h

end
end Packed674.Shared.PrivateGrid
