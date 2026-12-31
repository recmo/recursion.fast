import Sponge76Tower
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

theorem previous_value (c : KClaim E2) (l : Nat) :
    readInputs c l (previousWord z l) =
      (∑ i ∈ range 2037, laneBit z c l 0 (1+i) (2560*(125+l)+i)) +
      (∑ i ∈ range 31, laneBit z c l 0 (2438+i) (2560*(125+l)+2437+i)) := by
  rw [previous_reg,read_add,read_region _ _ _ _ _ (by decide),read_region _ _ _ _ _ (by decide)]
  refine congrArg₂ (· + ·) ?_ ?_ <;> refine sum_congr rfl fun i hi => ?_
  · have := mem_range.mp hi
    rw [laneBit,Nat.mul_zero,Nat.zero_add,outWord,stateWord,min_eq_left (by omega : i ≤ 2559)]
    rfl
  · have := mem_range.mp hi
    rw [laneBit,Nat.mul_zero,Nat.zero_add,outWord,stateWord,min_eq_left (by omega : 2437+i ≤ 2559),← Nat.add_assoc]
    rfl

theorem data_value (c : KClaim E2) (l : Nat) :
    readInputs c l (messageData z l) =
      (∑ i ∈ range (if l < 14 then 2038 else 2037), laneBit z c l 0 i (950272+17*i+l)) +
      (∑ i ∈ range 449, laneBit z c l 0 (2038+i) (1015868+512*l+i)) := by
  unfold messageData
  rw [read_add,read_region _ _ _ _ _ (by split <;> decide),read_region _ _ _ _ _ (by decide)]
  simp only [laneBit,Nat.mul_zero,zero_add]
  rfl

theorem statesBits (c : KClaim E2) (l start : Nat) :
    statesValue z c start l =
      ∑ m ∈ range (6-start), ∑ i ∈ range 3712,
        laneBit z c l (m+start) i (2560*(25*m+l)+min i 2559) := by
  refine sum_congr rfl fun m _ => sum_congr rfl fun i _ => ?_
  rfl

theorem laneBit_value (top : Bool) (c : KClaimF) (l : Nat) :
    evaluate (fun k => laneDecoded top l (laneAt z c k l)) =
      statesValue z c.dec (if top then 0 else 1) l +
        if top then 0 else auxiliary z c.dec l := by
  cases top <;> by_cases hl : l < 17 <;>
    simp only [laneDecoded,statesBits,auxiliary,previous_value,data_value,hl,Bool.false_eq_true,
      ↓reduceIte,add_zero,evaluate_add,evaluate_sum,laneBit_eq]

theorem layerBit_value (top : Bool) (c : KClaimF) :
    evaluate (fun k => layerDecoded z c top k) =
      ∑ l ∈ range 25, (statesValue z c.dec (if top then 0 else 1) l +
        if top then 0 else auxiliary z c.dec l) := by
  unfold layerDecoded
  rw [evaluate_sum]
  exact sum_congr rfl fun l _ => laneBit_value z top c l

end
end Trial.Entry.Capture.Sponge
