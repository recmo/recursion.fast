import Physical76

namespace Trial.Entry.Capture
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Packed674 Packed674.BEEP
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

def stack (z : Idx → E2) := unpackStack32 (Bridge.unpack z)

theorem decodedWord_eq (z : Idx → E2) (n : Nat) :
    decodedWord z n = invOnePlusG * ofK2 (stack z n) := by
  have b : 1 + invOnePlusG = invOnePlusG * ofK2 g := by
    rw [← betaE2_eq,← one_add_betaE2,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  rw [decodedWord,b,stack,unpackStack32]
  simp only [ofK2,map_add,map_mul,mul_add,mul_assoc]

def unscaled (z : Idx → E2) (p : List FE2) (s : Span) :=
  ∑ j ∈ range s.count,
    eqAtF (p.map FE2.toE2) (s.src+j) * ofK2 (stack z (s.dst+j))

theorem spanValue_eq (z : Idx → E2) (p : List FE2) (s : Span) :
    spanValue z p s = invOnePlusG * unscaled z p s := by
  rw [spanValue,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,unscaled,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [decodedWord_eq,eqAtFB_eq,toE2_eqAtF]
  ac_rfl

theorem scalar_eq (z : Idx → E2) (p : List FE2) :
    stackValue z (Bridge.placed (typedTerms p)) =
      invOnePlusG * (spans.map (unscaled z p)).sum := by
  rw [stack_typed]
  suffices ∀ ss : List Span, (ss.map (spanValue z p)).sum =
      invOnePlusG * (ss.map (unscaled z p)).sum from this spans
  intro ss
  induction ss with
  | nil => simp
  | cons s ss ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,spanValue_eq,mul_add]

theorem omitted_zero (z : Idx → E2) (i : Nat)
    (h : (154602 ≤ i ∧ i < 17*16384) ∨ (48*16384 ≤ i ∧ i < 53*16384)) :
    stack z (if i < 17*16384 then 393216+i else i-7*16384) = 0 := by
  let n := if i < 17*16384 then 393216+i else i-7*16384
  have hn : Bridge.route (n/2) = none := omitted_typed i h
  change stack z n = 0
  simp [stack,unpackStack32,Bridge.unpack,show 2*n/4=n/2 by omega,
    show (2*n+1)/4=n/2 by omega,hn]

end
end Trial.Entry.Capture
