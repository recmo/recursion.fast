import Sponge76Claims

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

def region (a n : Nat) (f : Nat → K) (i : Nat) :=
  if a ≤ i ∧ i < a+n then f (i-a) else 0

def readInputs (c : KClaim E2) (l : Nat) (f : Nat → K) :=
  ∑ i ∈ range 3712, eqAtF c.point i * weighted c l (f i)

theorem weighted_add (c : KClaim E2) (l : Nat) (x y : K) :
    weighted c l (x+y) = weighted c l x + weighted c l y := by
  simp only [weighted,LeanVM.Protocol.KeccakGkr.toBitVec_add,BitVec.getLsbD_xor,
    bitF_xor,mul_add,sum_add_distrib]

theorem weighted_zero (c : KClaim E2) (l : Nat) : weighted c l 0 = 0 := by
  simp [weighted,show (0:K).toBitVec = (0:BitVec 64) from rfl,bitF]

theorem read_add (c : KClaim E2) (l : Nat) (f g : Nat → K) :
    readInputs c l (fun i => f i + g i) = readInputs c l f + readInputs c l g := by
  simp only [readInputs,weighted_add,mul_add,sum_add_distrib]

theorem read_region (c : KClaim E2) (l a n : Nat) (f : Nat → K) (h : a+n ≤ 3712) :
    readInputs c l (region a n f) = ∑ i ∈ range n, eqAtF c.point (a+i) * weighted c l (f i) := by
  rw [readInputs,show 3712=a+n+(3712-(a+n)) by omega,sum_range_add,sum_range_add]
  have low : (∑ i ∈ range a, eqAtF c.point i * weighted c l (region a n f i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    rw [region,ite_eq_right (by omega),weighted_zero,mul_zero]
  have high : (∑ i ∈ range (3712-(a+n)), eqAtF c.point (a+n+i) *
      weighted c l (region a n f (a+n+i))) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [region,ite_eq_right (by omega),weighted_zero,mul_zero]
  rw [low,high,zero_add,add_zero]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [region,ite_eq_left (by omega),Nat.add_sub_cancel_left]

def continuation (i : Nat) : Bool := (1 ≤ i && i < 2038) || (2438 ≤ i && i < 2469)

def previousWord (l i : Nat) := if continuation i then outWord z l (i-1) else 0

theorem previous_reg (l : Nat) :
    previousWord z l = fun i =>
      region 1 2037 (fun x => outWord z l x) i +
      region 2438 31 (fun x => outWord z l (2437+x)) i := by
  funext i
  simp only [previousWord,continuation,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,region]
  split_ifs <;> try omega
  all_goals simp only [add_zero,zero_add]
  rw [show 2437+(i-2438)=i-1 by omega]

def messageData (l i : Nat) :=
  region 0 (if l < 14 then 2038 else 2037) (fun x =>
    unpackStack32 (Bridge.unpack z) (950272+17*x+l)) i +
  region 2038 449 (fun x => unpackStack32 (Bridge.unpack z) (1015868+512*l+x)) i

def auxiliary (c : KClaim E2) (l : Nat) :=
  readInputs c l (previousWord z l) + if l < 17 then readInputs c l (messageData z l) else 0

end
end Trial.Entry.Capture.Sponge
