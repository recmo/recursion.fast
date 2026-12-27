import ParentBits

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6 Lvm6.K Lvm6.KBB Lvm6.Ring Lvm6.Tower32 Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Placement
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section

def contribution (s : Stack) (w : Nat → E2) (j : Nat) :=
  w j * bitF (rowBit (parentColumn s) j)

theorem tag_sum (s : Stack) (w : Nat → E2) :
    ∑ j ∈ range 8, contribution s w j = w 1 + w 2 + w 3 + w 6 := by
  have e : ∑ j ∈ range 8, contribution s w j =
      ∑ j ∈ ({1,2,3,6} : Finset Nat), contribution s w j := by
    symm
    refine sum_subset (by decide) fun j hj ne => ?_
    simp only [mem_insert,mem_singleton] at ne
    rw [contribution,tag_bit s (mem_range.mp hj),decide_eq_false ne]
    simp [bitF]
  rw [e]
  norm_num [contribution,tag_bit s (show 1 < 8 by decide),tag_bit s (show 2 < 8 by decide),
    tag_bit s (show 3 < 8 by decide),tag_bit s (show 6 < 8 by decide),bitF,add_assoc]

theorem pad_sum (s : Stack) (w : Nat → E2) :
    ∑ j ∈ range 1080, contribution s w (520+j) = w 520 + w 1087 := by
  have e : ∑ j ∈ range 1080, contribution s w (520+j) =
      ∑ j ∈ ({0,567} : Finset Nat), contribution s w (520+j) := by
    symm
    refine sum_subset (by intro i hi; simp at hi ⊢; omega) fun j hj ne => ?_
    have h := mem_range.mp hj
    simp only [mem_insert,mem_singleton] at ne
    rw [contribution,pad_bit s (by omega) (by omega),decide_eq_false (by omega)]
    simp [bitF]
  rw [e]
  norm_num [contribution,pad_bit s (show 520 ≤ 520 by decide) (by decide),
    pad_bit s (show 520 ≤ 1087 by decide) (by decide),bitF]

def source (i : Nat) := yAddr (2499+i/4) (i%4)
def laneWeight (c : KClaim E2) (i j : Nat) := c.weights.getD (8+(64*i+j)) 0

def laneSum (s : Stack) (c : KClaim E2) (i : Nat) :=
  ∑ j ∈ range 64, laneWeight c i j * bitF ((unpackStack32 s (source i)).toBitVec.getLsbD j)

theorem body_sum (s : Stack) (c : KClaim E2) :
    ∑ j ∈ range 512, contribution s (fun j => c.weights.getD j 0) (8+j) =
      ∑ i ∈ range 8, laneSum s c i := by
  rw [show 512 = (8:Nat)*64 by decide,sum_range_mulK]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have h : 2499+i/4 < 2560 := by have := mem_range.mp hi; omega
  rw [contribution,child_bit s i j (mem_range.mp hi) (mem_range.mp hj),Placement.Y,ite_eq_left h]
  rfl

theorem payload_sum (s : Stack) (c : KClaim E2) :
    payload c s = eqAtF c.point 2501 * ∑ i ∈ range 8, laneSum s c i := by
  let w := fun j => c.weights.getD j 0
  have zero : ∑ j ∈ range 1600, w j * bitF (rowBit (Placement.column s) j) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [old_bit s (mem_range.mp hj)]
    simp [bitF]
  change eqAtF c.point 2501 * (∑ j ∈ range 1600, contribution s w j) -
    eqAtF c.point 2501 * (∑ j ∈ range 1600, w j * bitF (rowBit (Placement.column s) j)) -
    padding c = _
  rw [zero,mul_zero,sub_zero,show 1600 = (520:Nat)+1080 by decide,sum_range_add,pad_sum,
    show 520 = (8:Nat)+512 by decide,sum_range_add,tag_sum]
  have body : ∑ j ∈ range 512, contribution s w (8+j) = ∑ i ∈ range 8, laneSum s c i :=
    body_sum s c
  rw [body]
  simp only [padding,List.foldl_cons,List.foldl_nil,zero_add,w]
  ring

end
end Packed674.Shared.PrivateGrid
