import Sponge76Geometry

namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 90000
set_option maxRecDepth 8192
noncomputable section

variable (z : Idx → E2)

open LeanVM.Protocol.KeccakGkr (inState States)

theorem claim_eq (st : States) (c : KClaim E2) (f : Nat → Nat → Nat → K)
    (read : ∀ m i l j, m < 6 → i < 3712 → l < 25 → j < 64 →
      st m i (64*l+j) = (f m i l).toBitVec.getLsbD j) :
    claimSumB st 12 c.point c.weights =
      ∑ l ∈ range 25, ∑ m ∈ range 6, ∑ i ∈ range 3712,
        eqAtF c.point (4096*m+i) * weighted c l (f m i l) := by
  let g (m i : Nat) := eqAtF c.point (4096*m+i) *
    ∑ j ∈ range 1600, c.weights.getD j 0 * bitF (st m i j)
  have gs : claimSumB st 12 c.point c.weights = ∑ m ∈ range 6, ∑ i ∈ range 3712, g m i := by
    rw [← active_sum,claimSumB]
    refine sum_congr rfl fun t _ => ?_
    dsimp only [g]
    rw [show 4096*(t/2^12)+t%2^12=t from Nat.div_add_mod t 4096]
  rw [gs,sum_comm (s := range 25) (t := range 6)]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm (s := range 25) (t := range 3712)]
  refine sum_congr rfl fun i hi => ?_
  dsimp only [g]
  rw [show 1600=(25:Nat)*64 by decide,sum_range_mulK,← mul_sum]
  refine congrArg (_ * ·) (sum_congr rfl fun l hl => sum_congr rfl fun j hj => ?_)
  rw [read m i l j (mem_range.mp hm) (mem_range.mp hi) (mem_range.mp hl) (mem_range.mp hj)]

def statesValue (c : KClaim E2) (start l : Nat) :=
  ∑ m ∈ range (6-start), ∑ i ∈ range 3712, eqAtF c.point (4096*(m+start)+i) *
    weighted c l (stateWord z m l i)

def inputsValue (inp : Nat → Nat → K) (c : KClaim E2) (l : Nat) :=
  ∑ i ∈ range 3712, eqAtF c.point i * weighted c l (inp i l)

theorem top_eq (c : KClaim E2) (inp : Nat → Nat → K) :
    claimSumB (topStateOf 12 (inputCol z inp) (outWord z)) 12 c.point c.weights =
      ∑ l ∈ range 25, statesValue z c 0 l := by
  exact claim_eq _ c (fun m i l => stateWord z m l i)
    fun m i l j hm hi hl hj => top_at z inp m i l j hm (by omega) hl hj

theorem bottom_eq (c : KClaim E2) (inp : Nat → Nat → K) :
    claimSumB (statesOfB (inState 12 (inputCol z inp)) 4) 12 c.point c.weights =
      ∑ l ∈ range 25, (statesValue z c 1 l + inputsValue inp c l) := by
  rw [claim_eq _ c (fun m i l => if m = 0 then inp i l else stateWord z (m-1) l i)
    (fun m i l j _ hi hl hj => bottom_at z inp m i l j (by omega) hl hj)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_range_succ',add_comm (statesValue z c 1 l)]
  simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,Nat.mul_zero,zero_add]
  rw [add_comm]
  rfl

end
end Trial.Entry.Capture.Sponge
