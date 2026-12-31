import Sponge76Windows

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

def traceLane (l : Nat) : K :=
  if l = 14 then K.ofLane 1 else if l = 16 then K.ofLane 0x8000000000000000 else 0

def tracePad (c : KClaim E2) :=
  eqAtF c.point 2037 * (c.weights.getD (14*64) 0 + c.weights.getD (16*64+63) 0)

theorem weighted_one (c : KClaim E2) (l : Nat) (x : K) (j : Fin 64)
    (one : ∀ i : Fin 64, x.toBitVec.getLsbD i.val = decide (i = j)) :
    weighted c l x = c.weights.getD (64*l+j.val) 0 := by
  rw [weighted,sum_eq_single_of_mem j.val (mem_range.mpr j.isLt)]
  · simp [one j,bitF]
  · intro i hi ne
    have h := one ⟨i,mem_range.mp hi⟩
    simp only [decide_eq_false (show (⟨i,mem_range.mp hi⟩ : Fin 64) ≠ j from
      fun e => ne (congrArg Fin.val e))] at h
    simp [h,bitF]

theorem trace_value (c : KClaim E2) :
    (∑ l ∈ range 25, if l < 17 then eqAtF c.point 2037 * weighted c l (traceLane l) else 0) =
      tracePad c := by
  have eq : (∑ l ∈ range 25, if l < 17 then eqAtF c.point 2037 * weighted c l (traceLane l) else 0) =
      ∑ l ∈ ({14,16}:Finset Nat), if l < 17 then eqAtF c.point 2037 * weighted c l (traceLane l) else 0 := by
    symm
    refine sum_subset (by decide) fun l _ ne => ?_
    simp only [mem_insert,mem_singleton,not_or] at ne
    simp [traceLane,ne,weighted_zero]
  have low := weighted_one c 14 (K.ofLane 1) 0 (by decide)
  have high := weighted_one c 16 (K.ofLane 0x8000000000000000) 63 (by decide)
  rw [eq,sum_insert (by decide),sum_singleton,tracePad,mul_add]
  simp only [traceLane,ite_eq_left (by decide : 14 < 17),ite_eq_left (by decide : 16 < 17),
    ite_eq_right (by decide : (16:Nat) ≠ 14),↓reduceIte,low,high]
  rfl

end
end Trial.Entry.Capture.Sponge
