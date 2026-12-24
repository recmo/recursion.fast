import PackedBEEPFrontBits

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

theorem lane_eqP {n : Nat} (ws : List FE2) (u : Fin n → Bool) :
    laneProduct ws u = eqP (bitV u) (fun j => (ws.getD j.val 0).toE2) := by
  apply prod_congr rfl
  intro i _
  simp only [bitV]
  split <;> simp [CharTwo.add_self_eq_zero,sub_eq_add_neg,CharTwo.neg_eq]

theorem lane_kernel {n : Nat} (ws : List FE2) (len : ws.length = n) (i : Nat) :
    kernel ws i = laneProduct ws (laneBits n i) := by subst n; rfl

theorem cube_kernel (i j : Nat) (hi : i < 128) (hj : j < 128) :
    kernel (cubePtF 7 j) i = if i = j then 1 else 0 := by
  rw [lane_kernel _ (by simp [cubePtF] : (cubePtF 7 j).length = 7),lane_eqP]
  have point : (fun k : Fin 7 => ((cubePtF 7 j).getD k.val 0).toE2) =
      (bitV (laneBits 7 j) : Fin 7 → E2) := by
    funext k
    simp only [cubePtF,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left k.isLt,
      Option.getD_some,bitV,lane_bit_test]
    split <;> simp
  rw [point,eqP_bitV]
  have eq : laneBits 7 i = laneBits 7 j ↔ i = j :=
    ⟨fun h => (lane_number _ _ hi).symm.trans ((congrArg bitsToNat h).trans (lane_number _ _ hj)),
      fun h => h ▸ rfl⟩
  simp only [eq]

def frontWord (cl : FClaim) (i : Addr) :=
  cl.dec.1 (List.ofFn (bitV (laneBits 21 i.val)))

theorem front_mle (cl : FClaim) (h : Ring.Claim.Mle 21 cl.dec) (ws : List FE2)
    (len : ws.length = 21) :
    (cl.f ws).toE2 = ∑ i : Addr, frontWord cl i * kernel ws i.val := by
  let y := fun j : Fin 21 => (ws.getD j.val 0).toE2
  have point : (List.ofFn y).map FE2.ofE2 = ws := by
    apply List.ext_getElem
    · simp [len]
    intro i hi hj
    rw [List.getElem_map,List.getElem_ofFn]
    simp only [y,List.getD_eq_getElem?_getD,getElem?_pos ws i hj,Option.getD_some,FE2.ofE2_toE2]
  have top : cl.dec.1 (List.ofFn y) = (cl.f ws).toE2 := by simp only [FClaim.dec,point]
  rw [← top,h y]
  refine Fintype.sum_equiv (bitsEquiv 21) _ _ fun u => ?_
  have eq : laneBits 21 (bitsEquiv 21 u).val = u := by
    apply (bitsEquiv 21).injective
    exact Fin.ext ((bitsEquiv_val _).trans (lane_number 21 _ (bitsEquiv 21 u).isLt))
  rw [frontWord,lane_kernel _ len,eq,lane_eqP]

end
end Packed674.BEEP
