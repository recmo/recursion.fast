import PackedBEEPFrontWeight

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Basis

def stackValue (z : Idx → E2) (w : Addr → E2) :=
  ∑ i : Addr, w i * ofK2 (Packed674.decode z i)

def mixAnswers (v : ByteArray) (i : Nat) := (readE v (16*i)).toE2

def firstBatch (t : E2) (v : ByteArray) (r : E2) :=
  ∑ k, inferred sigma t (mixAnswers v 0) (mixAnswers v 1) (mixAnswers v 2) k * r ^ k.val

def mixLoss (T : Tup E2 4) (w : Addr → E2) (t : E2) (v : ByteArray) : Finset (Fin 1 → E2) :=
  if t = stackValue (stackPacked T) w then ∅ else
    (univ.filter fun r : E2 => firstBatch t v r = frontWeight w r T).image (fun r _ => r)

theorem mixLoss_bound (T : Tup E2 4) (w : Addr → E2) (t : E2) (v : ByteArray) :
    (mixLoss T w t v).card ≤ 3 := by
  rw [mixLoss]
  split
  · simp
  next h =>
    refine card_image_le.trans ?_
    simp_rw [firstBatch,frontWeight_eval]
    exact decoded_batch_bound _ _ _ _ _ _ h

theorem mixLoss_price (T : Tup E2 4) (w : Addr → E2) (t : E2) (v : ByteArray) :
    (mixLoss T w t v).card * 2^128 ≤ 4 * (2^128)^1 :=
  (Nat.mul_le_mul_right _ (mixLoss_bound T w t v)).trans (by decide)

theorem stack_holds (z : Idx → E2) (cl : FClaim)
    (value : cl.v.toE2 = stackValue z (frontWord cl)) :
    Ring.Claim.Holds 21 cl.dec (fun u => stackOf z (bitsToNat u)) := by
  unfold Ring.Claim.Holds
  rw [show cl.dec.2 = cl.v.toE2 from rfl,value,stackValue]
  refine Fintype.sum_equiv (bitsEquiv 21) _ _ fun u => ?_
  have eq : laneBits 21 (bitsEquiv 21 u).val = u := by
    apply (bitsEquiv 21).injective
    exact Fin.ext ((bitsEquiv_val _).trans (lane_number 21 _ (bitsEquiv 21 u).isLt))
  have decoded (i : Addr) : stackOf z i.val = Packed674.decode z i := by
    rw [stackOf,dite_eq_left i.isLt]
  rw [frontWord,eq]
  dsimp only
  rw [← bitsEquiv_val,decoded]

end
end Packed674.BEEP
