import PrivateRounds

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (inState lane_inState sbit roundsFrom_zero)
open Lvm.E2V Lvm6 Lvm6.K Lvm6.KBB Lvm6.Ring Lvm6.Tower32 Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Placement
open Packed674.Columns14.Internal RecursionFast RecursionFast.Keccak Lvm.Bits Lvm.KG Lvm.KSponge Lvm.Wots
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section

def rowBit (col : Nat → K) (j : Nat) :=
  statesOfB (inState 12 col) 4 0 2501 j

theorem bit_at (col : Nat → K) {j : Nat} (hj : j < 1600) :
    rowBit col j = (col (2501 + 4096*(j/64))).toBitVec.getLsbD (j%64) := by
  unfold rowBit statesOfB segStateB
  rw [show 4-4 = (0:Nat) by decide,roundsFrom_zero,sbit,lane_inState 12 _ 0 2501 (by omega)]
  rw [Nat.mul_zero,Nat.zero_add]
  rfl

theorem old_bit (s : Stack) {j : Nat} (hj : j < 1600) : rowBit (Placement.column s) j = false := by
  rw [bit_at _ hj,column_at s (by decide),ite_eq_left (by omega)]
  simp only [input,show cont 2501 = false by decide,Bool.false_eq_true,ite_false,
    msg,ite_eq_right (show ¬ 2501 < 2052 by decide),lt_self_iff_false,ite_self,add_zero]
  change (0 : BitVec 64).getLsbD _ = _
  simp

theorem new_bit (s : Stack) {j : Nat} (hj : j < 1088) :
    rowBit (parentColumn s) j =
      bbit (parentBytes (stDigest (st s 2499)) (stDigest (st s 2500)) (j/8)) (j%8) := by
  rw [bit_at _ (by omega),parent_at s (by decide),ite_eq_left (by omega),
    ite_eq_right (show ¬ cont 2501 = true by decide),zero_add,ite_eq_left (by omega),
    ← parent_input s _ (by unfold rate; omega)]
  unfold bbit
  rw [msgBytes_bit _ _ _ (by omega),show j/8/8 = j/64 by omega,show 8*(j/8%8)+j%8 = j%64 by omega]

theorem unused_bit (s : Stack) {j : Nat} (h : 1088 ≤ j) (hj : j < 1600) :
    rowBit (parentColumn s) j = false := by
  rw [bit_at _ hj,parent_at s (by decide),ite_eq_left (by omega),
    ite_eq_right (show ¬ cont 2501 = true by decide),zero_add,ite_eq_right (by omega)]
  change (0 : BitVec 64).getLsbD _ = _
  simp

theorem child_bit (s : Stack) (i j : Nat) (hi : i < 8) (hj : j < 64) :
    rowBit (parentColumn s) (8+(64*i+j)) =
      (Placement.Y s (2499+i/4) (i%4)).toBitVec.getLsbD j := by
  rw [new_bit s (by omega),← child_digest,← child_digest,parentBytes,
    ite_eq_right (by omega)]
  split
  · rw [digOfW_get _ (by omega),bbit_byteW _ (by omega) (by omega),
      show ((8+(64*i+j))/8-1)%32/8 = i%4 by omega,show 2499+i/4 = 2499 by omega,
      show 8*(((8+(64*i+j))/8-1)%32%8)+(8+(64*i+j))%8 = j by omega]
    rfl
  · rw [ite_eq_left (by omega),digOfW_get _ (by omega),bbit_byteW _ (by omega) (by omega),
      show ((8+(64*i+j))/8-33)%32/8 = i%4 by omega,show 2499+i/4 = 2500 by omega,
      show 8*(((8+(64*i+j))/8-33)%32%8)+(8+(64*i+j))%8 = j by omega]
    rfl

theorem tag_bit (s : Stack) {j : Nat} (h : j < 8) :
    rowBit (parentColumn s) j = decide (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 6) := by
  rw [new_bit s (by omega),Nat.div_eq_of_lt h,parentBytes,ite_eq_left rfl,Nat.mod_eq_of_lt h]
  interval_cases j <;> decide

theorem pad_bit (s : Stack) {j : Nat} (h : 520 ≤ j) (hj : j < 1600) :
    rowBit (parentColumn s) j = decide (j = 520 ∨ j = 1087) := by
  by_cases k : j < 1088
  · rw [new_bit s k,parentBytes,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),padAt]
    change bbit (if j/8 = 65 then (1:UInt8) else if j/8%136 = 135 then 0x80 else 0) _ = _
    rw [Nat.mod_eq_of_lt (show j/8 < 136 by omega)]
    split
    · have l : j < 528 := by omega
      interval_cases j <;> decide
    · split
      · have l : 1080 ≤ j := by omega
        interval_cases j <;> decide
      · simp [bbit,show j ≠ 520 by omega,show j ≠ 1087 by omega]
  · rw [unused_bit s (by omega) hj,decide_eq_false (by omega)]

end
end Packed674.Shared.PrivateGrid
