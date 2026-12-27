import ParentLoop

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.KBB Lvm6.Ring Finset
open Packed674.Columns14.Internal Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section

theorem parentAddr_eq (i a : Nat) (ha : a < 2) :
    parentAddr (2*i+a) = 2*source i+a := by
  unfold parentAddr source cell Placement.yAddr Placement.rows Placement.states
  omega

theorem coeff_decode (r : Packed674.Compact.Result) (i a : Nat) (hi : i < 8) (ha : a < 2) :
    (coefficients r)[2*i+a]!.toE2 =
      ∑ k : Fin 32, (r.state.weights k).toE2 *
        invFrobE2 k.val (eqAtF r.sp.1.dec.point 2501) * limbCoeff r.sp.1.dec i a k := by
  rw [coefficients_read r i a hi ha,← coe_tE,map_sum,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  have eq : (⟨k.val%32,by omega⟩ : Fin 32) = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  simp only [coe_tE,contributions,eq,toE2_mul',toE2_invFrobFE2,eqAtFB_eq,toE2_eqAtF,
    laneCoeff_eq _ i a hi ha k,KClaimF.dec]

theorem eval_table (s : Stack) (n : Nat) (f : Nat → Nat) (c : Nat → FE2) :
    evalTerms s Extra.readLimb (Array.ofFn fun i : Fin n => (f i.val,c i.val)) =
      ∑ i ∈ range n, (c i).toE2 * Extra.readLimb (f i) (stackLimbs s) := by
  simp only [evalTerms,Array.toList_ofFn,List.map_ofFn,List.sum_ofFn,LinearMap.sum_apply,
    Function.comp_apply,LinearMap.smul_apply,smul_eq_mul,← Fin.sum_univ_eq_sum_range]

theorem parent_eval (s : Stack) (r : Packed674.Compact.Result) :
    evalTerms s Extra.readLimb (Packed674.Columns14.Internal.parentTerms r) =
      ∑ k, (r.state.weights k).toE2 * parentTerms s r.sp.1.dec k := by
  rw [loop_eq,eval_table s 16 parentAddr (fun j => (coefficients r)[j]!),
    show 16 = 8*2 by decide,sum_range_mulK]
  simp only [parentTerms,laneTerms,mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun a ha => ?_
  have hi' := mem_range.mp hi
  have ha' := mem_range.mp ha
  rw [coeff_decode r i a hi' ha',parentAddr_eq i a ha',limb_at _ _ (source_bound hi' ha'),sum_mul]
  simp only [ofK2,mul_assoc]

end
end Packed674.Shared.PrivateGrid
