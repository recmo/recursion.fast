import PrivateDigest

namespace Packed674.Shared.PrivateGrid
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V
open Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
attribute [local irreducible] blocks TwinRuns.paired groupStart

theorem group_scale (l : Link) (ρ : FE2) (bs : List Block) (t : GroupState) :
    (bs.foldl (groupStep l ρ) t).2.1.toE2 = t.2.1.toE2 * ρ.toE2^bs.length := by
  induction bs using List.reverseRecOn with
  | nil => simp
  | append_singleton bs b ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_singleton]
    change ((_ * ρ) : FE2).toE2 = _
    rw [toE2_mul',ih,pow_succ,mul_assoc]

theorem scale_seven (l : Link) (ρ : FE2) : (groupResult l ρ).2.1.toE2 = ρ.toE2^7 := by
  have n := congrArg List.length Algebra.physical_layout.1
  rw [List.length_map] at n
  have m : blocks.toList.length = 6 := n
  rw [groupResult,group_scale,m,groupStart]
  exact (pow_succ' ρ.toE2 6).symm

end Packed674.Shared.PrivateGrid
