import PrivateAlignment

namespace Packed674.Shared.PrivateGrid
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V
open Packed674.Columns14.Internal Packed674.Columns14.Internal.Algebra Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
attribute [local irreducible] blocks leftBlocks rightBlocks groupStep groupStart groupValue
  checkedData liveCache liveLay liveOk

theorem group_equations (x : Hdr) (s : Stack) (r : Output) (ρ : FE2)
    (shape : Shape (decodeEnd r)) : GroupEquations x s r ρ := by
  let p := decodeEnd r
  let l := r.link
  let pub := publicWords x
  let z := Placement.view s pub
  let t := groupStart l ρ
  have n : (p.point.take 23).length = sizeOfBlocks leftBlocks := by
    rw [List.length_take,phase_sizes.1,show p.point.length = 44 from shape.2.2.2.1]
    rfl
  have m : p.ry.length = sizeOfBlocks rightBlocks := shape.2.1.trans phase_sizes.2.symm
  have first : t.2.2.2.1 = 0 ∧ t.2.1.toE2 = ρ.toE2^(1+0) ∧ t.2.2.2.2.toE2 = 1 := by
    simp [t,groupStart]
  obtain ⟨ix,sc,del₁,val₁⟩ := segment l ρ s pub leftBlocks (fun _ h => by rw [leftBlocks] at h; exact List.mem_of_mem_take h)
    0 both_sequential.1 _ _ n (left_aligned r shape) t 0 first.1 first.2.1
  obtain ⟨_,_,del₂,val₂⟩ := segment l ρ s pub rightBlocks (fun _ h => by rw [rightBlocks] at h; exact List.mem_of_mem_drop h)
    23 both_sequential.2 _ _ m (right_aligned r shape) _ _ ix sc
  have split : blocks.toList = leftBlocks ++ rightBlocks := by
    rw [leftBlocks,rightBlocks,List.take_append_drop]
  have total : weighted l ρ.toE2 0 (groupValues p z) = groupPart p x s ρ.toE2 := by
    rw [weighted_sum,group_count]
    simp only [Nat.zero_add,groupPart,p,decodeEnd,z,pub,l]
  rw [groupValues,weighted_append,values_length] at total
  unfold GroupEquations groupResult
  rw [split,List.foldl_append]
  constructor
  · rw [del₂,del₁,first.2.2,one_mul,phase_sizes.1,phase_sizes.2]
    rfl
  · rw [val₂,val₁,add_assoc,← total]

theorem final_opening (x : Hdr) (flag : Lvm6.V.flagB = true) (stmt : Digest) (s : Stack)
    (raw : ByteArray) (out : Packed674.Compact.Result × Extra)
    (ok : (out.2.combined (out.1.claim x)).dec.Holds 21 s) :
    ∀ e, captured stmt raw out e → Shape e.p → e.holds x stmt s :=
  opening_holds x flag stmt s raw out (group_equations x s) ok

end
end Packed674.Shared.PrivateGrid
