import Sponge76Decode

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

def evaluate (x : Fin 32 → E2) := ∑ k : Fin 32, frobE2 k.val (x k)

theorem evaluate_sum (s : Finset Nat) (f : Fin 32 → Nat → E2) :
    evaluate (fun k => ∑ i ∈ s, f k i) = ∑ i ∈ s, evaluate (fun k => f k i) := by
  simp only [evaluate,frobE2_sum]
  exact sum_comm

theorem evaluate_add (a b : Fin 32 → E2) :
    evaluate (fun k => a k + b k) = evaluate a + evaluate b := by
  simp only [evaluate,frobE2_add,sum_add_distrib]

theorem evaluate_mul (x : E2) (a : Fin 32 → E2) :
    evaluate (fun k => invFrobE2 k.val x * a k) = x * evaluate a := by
  simp only [evaluate,frobE2_mul,frobE2_invFrobE2,mul_sum]

def bits64 (wt : Nat → E2) (n : Nat) :=
  ∑ j ∈ range 64, wt j * bitF ((unpackStack32 (Bridge.unpack z) n).toBitVec.getLsbD j)

def towerCoeff (wt : Nat → E2) (a : Nat) (k : Fin 32) :=
  ∑ b : Fin 32, tau32E2 b * invFrobE2 k.val (encodeTW wt a b.val)

theorem bits64_eq (wt : Nat → E2) (n : Nat) :
    evaluate (fun k => ∑ a ∈ range 2, towerCoeff wt a k * ofK2 (Bridge.unpack z (2*n+a))) =
      bits64 z wt n := by
  unfold bits64 unpackStack32
  rw [sum_bitF_unpack_eq_encodeTW _ (Bridge.unpack_low z (2*n)) (Bridge.unpack_low z (2*n+1))]
  rw [evaluate_sum]
  refine sum_congr rfl fun a ha => ?_
  have e : (if a = 0 then Bridge.unpack z (2*n) else Bridge.unpack z (2*n+1)) =
      Bridge.unpack z (2*n+a) := by
    have := mem_range.mp ha
    interval_cases a <;> rfl
  rw [e]
  simp only [evaluate,towerCoeff,sum_mul,frobE2_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [bitOf32_eq_tr32 (Bridge.unpack_low z _) b,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [frobE2_mul,frobE2_mul,frobE2_invFrobE2,frobE2_mul]
  ring

theorem enc_eq (w : List E2) (k : Fin 32) (l a : Nat) :
    SPB.encK (w.map (invFrobE2 k.val)) l a = towerCoeff (fun j => w.getD (64*l+j) 0) a k := by
  unfold SPB.encK towerCoeff
  refine sum_congr rfl fun b _ => ?_
  rw [invFrobE2_encodeTW]
  apply congrArg (tau32E2 b * ·)
  apply congrArg (fun f => encodeTW f a b.val)
  funext j
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[64*l+j]? <;> simp [invFrobE2_zero]

def laneBit (c : KClaim E2) (l m i n : Nat) :=
  eqAtF c.point (4096*m+i) * bits64 z (fun j => c.weights.getD (64*l+j) 0) n

theorem laneBit_eq (c : KClaimF) (l m i n : Nat) :
    evaluate (fun k => laneAt z c k l m i n) = laneBit z c.dec l m i n := by
  simp only [laneAt,laneBit,← invFrobE2_eqAtF,evaluate_mul,enc_eq]
  rw [← bits64_eq]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]

def parentBit (c : KClaim E2) :=
  eqAtF c.point 2487 *
    ∑ j ∈ range 8, bits64 z (Packed674.Shared.PrivateGrid.laneWeight c j)
      (2560*(125+j%4)+(2485+j/4))

theorem parentBit_eq (c : KClaimF) :
    evaluate (fun k => parentDecoded z c k) = parentBit z c.dec := by
  simp only [parentDecoded,parentBit,← invFrobE2_eqAtF,evaluate_mul]
  rw [evaluate_sum]
  simp only [bits64_eq,show Packed674.Shared.PrivateGrid.limbCoeff c.dec = (fun j => towerCoeff (Packed674.Shared.PrivateGrid.laneWeight c.dec j)) from rfl]

end
end Trial.Entry.Capture.Sponge
