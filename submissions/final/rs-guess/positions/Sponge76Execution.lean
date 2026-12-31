import Sponge76Residual

namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
noncomputable section

variable (z : Idx → E2)

open LeanVM.Semantics LeanVM.Protocol.KeccakGkr
open RecursionFast.Keccak Lvm.KSponge Lvm.KG
def valid : Prop :=
  RegionValidB 12 (spongeColumn z) ∧ OutRel29 12 25 (spongeColumn z) (outWord z)

def extendedOut (i l : Nat) : K :=
  if i < 2560 then outWord z l i
  else LeanVM.Protocol.KeccakGkr.laneWord (keccakF1600 (inState 12 (spongeColumn z) 0 i)) l

def rowState := yState (extendedOut z)

theorem relation (good : valid z) :
    SpongeRel 12 (spongeColumn z) (extendedOut z) (msgWord z) continuation where
  out i _ l hl := by
    unfold extendedOut
    split
    · exact good.2 l hl i (by omega)
    · rfl
  link i hi l hl := by
    rw [show 2^12=(4096:Nat) by decide,spongeColumn,inputCol_at _ _ _ _ hi,ite_eq_left hl]
    unfold inputWord previousWord
    by_cases h : continuation i = true
    · have lt : i-1 < 2560 := by
        simp only [continuation,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
        omega
      simp only [h,extendedOut,lt,↓reduceIte]
    · simp [h]
  cont0 := rfl

theorem signature_row (good : valid z) (r : Nat) (hr : r < 449) :
    BlockPerm (xorMsg (if 400 ≤ r ∧ r < 431 then rowState z (2038+r-1) else zeroSt)
      (msgBytes (msgWord z) (2038+r))) (rowState z (2038+r)) := by
  have h := row_perm 12 _ _ _ _ (relation z good) (i := 2038+r) (by omega)
  have hc : continuation (2038+r) = true ↔ 400 ≤ r ∧ r < 431 := by
    simp only [continuation,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    omega
  simpa only [prevState,hc,rowState] using h

theorem parent_message (l : Nat) : msgWord z 2487 l = parentInput z l := by
  have a : ¬ (0 ≤ 2487 ∧ 2487 < (if l < 14 then 2038 else 2037 : Nat)) := by
    split <;> decide
  simp only [msgWord,messageData,region,ite_eq_right a,
    ite_eq_right (by decide : ¬ (2038 ≤ 2487 ∧ 2487 < 2038+449)),
    ite_eq_right (by decide : ¬ (2037 ≤ 2487 ∧ 2487 < 2037+1)),
    ite_eq_left (by decide : 2487 ≤ 2487 ∧ 2487 < 2487+1),zero_add]

theorem state_shift (i : Nat) (hi : i < 2) :
    Placement.st (parentStack z) (2499+i) = rowState z (2485+i) := by
  apply Vector.ext
  intro l hl
  simp only [Placement.st,rowState,yState,Vector.getElem_ofFn,Placement.Y,
    ite_eq_left (by omega : 2499+i < 2560),extendedOut,ite_eq_left (by omega : 2485+i < 2560),
    outWord,stateWord,min_eq_left (by omega : 2485+i ≤ 2559)]
  unfold unpackStack32 parentStack yAddr states Placement.rows
  rw [show 2*((25*(6-1)+l)*2560+(2499+i))-28=2*(2560*(25*5+l)+(2485+i)) by omega,
    show 2*((25*(6-1)+l)*2560+(2499+i))+1-28=2*(2560*(25*5+l)+(2485+i))+1 by omega]

theorem parent_input (i : Nat) (hi : i < rate) :
    msgBytes (msgWord z) 2487 i =
      parentBytes (stDigest (rowState z 2485)) (stDigest (rowState z 2486)) i := by
  rw [← state_shift z 0 (by decide),← state_shift z 1 (by decide),
    ← Packed674.Shared.PrivateGrid.parent_input _ i hi,msgBytes,parent_message]
  rfl

theorem parent_node (good : valid z) :
    stDigest (rowState z 2487) =
      nodeStmt (stDigest (rowState z 2485)) (stDigest (rowState z 2486)) := by
  have perm := row_perm 12 _ _ _ _ (relation z good) (i := 2487) (by decide)
  rw [prevState,ite_eq_right (by decide : ¬ continuation 2487 = true)] at perm
  refine nodeStmt_block _ _ _ _ ?_ ?_ ?_ ?_ perm
  · rw [parent_input z 0 (by decide)]
    rfl
  · intro j hj
    rw [parent_input z _ (by unfold rate; omega),parentBytes,ite_eq_right (by omega),
      ite_eq_left (by omega)]
    simp only [show 1+j-1=j by omega,Nat.mod_eq_of_lt hj]
  · intro j hj
    rw [parent_input z _ (by unfold rate; omega),parentBytes,ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left (by omega)]
    simp only [show 33+j-33=j by omega,Nat.mod_eq_of_lt hj]
  · intro j hj h
    rw [parent_input z _ h,parentBytes,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

end
end Trial.Entry.Capture.Sponge
