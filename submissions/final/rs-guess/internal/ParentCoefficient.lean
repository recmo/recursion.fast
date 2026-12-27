import PrivateReads

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674.Unified.Terminal Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

def laneCoeff (c : KClaimF) (i a k : Nat) : FE2 :=
  let w := (Grid.powerRows (c.weights.extract 8 520)).getD k #[]
  (List.range 64).foldl (fun v j => v + FE2.mulK (w.getD (64*i+j) 0) (sigma32FK a j)) 0

theorem fold_add (n : Nat) (f : Nat → FE2) :
    (List.range n).foldl (fun v j => v + f j) 0 = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,sum_range_succ]

theorem extract_weight (c : KClaimF) (k : Fin 32) (z : Nat) (hz : z < 512) :
    ((((c.weights.extract 8 520).map (invFrobFE2 k.val)).toList.map FE2.toE2).getD z 0) =
      invFrobE2 k.val (c.dec.weights.getD (8+z) 0) := by
  simp only [KClaimF.dec,List.getD_eq_getElem?_getD,List.getElem?_map,Array.getElem?_toList,
    Array.getElem?_map,Array.getElem?_extract]
  by_cases h : 8+z < c.weights.size
  · rw [ite_eq_left (by omega),Array.getElem?_eq_getElem h]
    simp only [Option.map_some,Option.getD_some,toE2_invFrobFE2]
  · rw [ite_eq_right (by omega),Array.getElem?_eq_none (by omega)]
    simp only [Option.map_none,Option.getD_none,invFrobE2_zero]

theorem laneCoeff_eq (c : KClaimF) (i a : Nat) (hi : i < 8) (ha : a < 2) (k : Fin 32) :
    (laneCoeff c i a k.val).toE2 = limbCoeff c.dec i a k := by
  let w := (c.weights.extract 8 520).map (invFrobFE2 k.val)
  have he : laneCoeff c i a k.val = encKF w.toList i a := by
    dsimp only [laneCoeff]
    rw [Grid.powerRows_eq _ k]
    simp only [fold_add,encKF,sum_tau32_encodeTW_FE2 _ a ha,
      List.getD_eq_getElem?_getD,Array.getElem?_toList,Array.getD_eq_getD_getElem?,w]
  rw [he,toE2_encKF,SPB.encK,limbCoeff]
  refine sum_congr rfl fun b _ => ?_
  rw [invFrobE2_encodeTW]
  apply congrArg (tau32E2 b * ·)
  unfold encodeTW
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  dsimp only
  rw [show (w.toList.map FE2.toE2).getD (64*i+j) 0 = invFrobE2 k.val (laneWeight c.dec i j)
    from extract_weight c k (64*i+j) (by omega)]

end Packed674.Shared.PrivateGrid
