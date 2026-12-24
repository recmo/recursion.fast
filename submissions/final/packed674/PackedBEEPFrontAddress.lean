import PackedBEEPFrontDual
import PackedBEEPFrontTwist

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def projectedPoint (ws : List FE2) (j : Nat) :=
  [dualCoordinates.1,dualCoordinates.2.1] ++ ws.drop 6 ++ cubePtF 7 j ++ ws.take 6

theorem point_length (ws : List FE2) (len : ws.length = 12) (j : Nat) :
    (projectedPoint ws j).length = 21 := by simp [projectedPoint,cubePtF,len]

theorem address_kernel (ws : List FE2) (len : ws.length = 12) (j : Nat) (hj : j < 128)
    (i : Idx) (u : Fin 4) :
    dualCoordinates.2.2.toE2 * kernel (projectedPoint ws j) (address (i,u)).val =
      dual u * kernel ws i.val * (if i.val/4096 = j then 1 else 0) := by
  let pair := [dualCoordinates.1,dualCoordinates.2.1]
  let a := (address (i,u)).val
  have addr : a = 4 * (8192 * (i.val % 64) + i.val / 64) + u.val := rfl
  have size : i.val < 524288 := i.isLt
  have ls : (ws.drop 6).length = 6 := by simp [len]
  have lt : (ws.take 6).length = 6 := by simp [len]
  have lc : (cubePtF 7 j).length = 7 := by simp [cubePtF]
  have low : kernel pair a = kernel pair u.val := by
    apply kernel_congr
    change a%4 = u.val%4
    omega
  have mid : kernel (ws.drop 6) (a/4) = kernel (ws.drop 6) (i.val/64) := by
    apply kernel_congr
    rw [ls]; change a/4%64 = i.val/64%64
    omega
  have endp : kernel (ws.take 6) (a/32768) = kernel (ws.take 6) i.val := by
    apply kernel_congr
    rw [lt]; change a/32768%64 = i.val%64
    have upper : i.val/64 < 8192 := by omega
    have rem := Nat.mod_lt i.val (by decide : 0 < 64)
    have eq : a/32768 = i.val%64 := by omega
    rw [eq,Nat.mod_mod]
  have cube : kernel (cubePtF 7 j) (a/256) = if i.val/4096 = j then 1 else 0 := by
    rw [← kernel_mod,lc,show a/256%2^7 = i.val/4096 from last_seven i u,cube_kernel _ _ (by omega) hj]
  have alpha := kernel_append (ws.take 6) (ws.drop 6) i.val
  rw [List.take_append_drop,lt] at alpha
  change _ * kernel (pair ++ ws.drop 6 ++ cubePtF 7 j ++ ws.take 6) a = _
  rw [kernel_append,kernel_append,kernel_append,List.length_append,List.length_append,
    List.length_append,show pair.length = 2 from rfl,ls,lc,show (2:Nat)^2 = 4 from rfl,
    show (2:Nat)^(2+6) = 256 from rfl,show (2:Nat)^(2+6+7) = 32768 from rfl,low,mid,endp,cube,alpha]
  rw [← mul_assoc,← mul_assoc,← mul_assoc,show dualCoordinates.2.2.toE2 * kernel pair u.val = dual u from dual_spec u]
  ring

end
end Packed674.BEEP
