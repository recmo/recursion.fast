import PackedBEEPFrontPoint

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine

def DotAgrees (dot : Dot7) (cl : FClaim) :=
  ∀ lo hi : List FE2, ∀ vs : Array FE2, lo.length = 8 → hi.length = 6 →
    dot lo hi vs.toList vs = dot7 cl.f lo hi vs.toList

def frontComponent (dot : Dot7) (ws : List FE2) (p : Array FE2) (k : Nat) :=
  let vals := p.map (twist k)
  twist ((4-k)%4) (dot ((frontArgs ws).map (twist k)) ((ws.take 6).map (twist k)) vals.toList vals)

theorem twisted_get (p : Array FE2) (i : Nat) (hi : i < p.size) (k : Fin 4) :
    (((p.map (twist k.val)).toList.getD i 0).toE2) = twists k (highE p i) := by
  rw [Array.toList_map,List.getD_eq_getElem?_getD,List.getElem?_map,
    getElem?_pos p.toList i (by simpa using hi),Option.map_some,Option.getD_some,
    Array.getElem_toList,twist_spec,highE,getElem!_pos p i hi]

theorem component_at (dot : Dot7) (cl : FClaim) (ok : DotAgrees dot cl)
    (h : Ring.Claim.Mle 21 cl.dec) (ws : List FE2) (len : ws.length = 12)
    (p : Array FE2) (size : 128 ≤ p.size) (k : Fin 4) :
    dualCoordinates.2.2.toE2 * (frontComponent dot ws p k.val).toE2 =
      ∑ i : Idx, column (frontWord cl) i k * kernel ws i.val * highE p (i.val/4096) := by
  rw [frontComponent,twist_inverse,ok _ _ _ (by simp [frontArgs,len]) (by simp [len]),
    dot7,toE2_sumR,map_sum,mul_sum]
  have term (j : Nat) (hj : j ∈ range 128) :
      dualCoordinates.2.2.toE2 * (twists k).symm
        (cl.f ((frontArgs ws).map (twist k.val) ++ cubePtF 7 j ++ (ws.take 6).map (twist k.val)) *
          (p.map (twist k.val)).toList.getD j 0).toE2 =
      ∑ i : Idx, column (frontWord cl) i k * kernel ws i.val *
        (if i.val/4096 = j then 1 else 0) * highE p j := by
    have lt := mem_range.mp hj
    rw [FE2.fe2_mul_eq,map_mul,twisted_get _ _ (lt.trans_le size),RingEquiv.symm_apply_apply,
      ← mul_assoc,point_map,project_point _ h _ len j lt,sum_mul]
  rw [sum_congr rfl term,sum_comm]
  apply sum_congr rfl
  intro i _
  have lt : i.val/4096 < 128 := by have hi : i.val < 524288 := i.isLt; omega
  rw [sum_eq_single_of_mem (i.val/4096) (mem_range.mpr lt)]
  · simp
  · intro j _ ne; simp [Ne.symm ne]

end
end Packed674.BEEP
