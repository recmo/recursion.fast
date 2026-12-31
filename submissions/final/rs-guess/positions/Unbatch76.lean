import Backward76

namespace Trial.Entry.Opening.Trace
open RecursionFast LeanVM.Parameters Lvm Lvm6 Lvm6.Balanced Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Machine Basis BEEP Adaptive Machine.Future
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem front_tail (ts : List Bridge.Term) (r : E2) :
    Columns14.IgnoresTail 24832 (frontWeight (Bridge.placed ts) r) := by
  intro lo hi w
  rw [frontWeight_apply,frontWeight_apply]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i.val/16 < 24832
  · rw [Columns14.low_read (b:=15) (n:=24832) (by decide) (by decide) _ _ _ _ _ h]
  · have far : Bridge.capacity ≤ i.val := by unfold Bridge.capacity Bridge.height; omega
    simp [Bridge.placed_column,Bridge.outside ts i.val far]

theorem First.truncate {W : Weight} (hw : Columns14.IgnoresTail 24832 W)
    (a : First) (lo hi : Nat → E2) :
    a.projected W (message (24832+4) (Columns14.splitInput 24832 lo hi)) =
      a.projected W (message 24832 lo) := by
  rw [First.projected_expand,First.projected_expand,hw]

theorem First.unbatch (a : First) (W : Weight) (hw : Columns14.IgnoresTail 24832 W)
    (T : Tup E2 4) (r t : FE2) (tail : Array FE2) (terms : Array Term)
    (ss rows : Array Packed674.Sample)
    (safe : (fun _ => r.toE2) ∉ switchEvent
      (a.projected W (Columns14.full 8 (interleaved 1 T) tail) - t.toE2)
      (Columns14.full 8 (interleaved 1 T) tail) (ss++rows).toList)
    (eq : a.send W r (ss++rows).toList T =
      (Columns14.mix 8 r tail t terms (ss++rows).toList).1.toE2) :
    a.projected W (Columns14.full 8 (interleaved 1 T) tail) = t.toE2 ∧
    passes ss.toList (m := 0) (fun _ => Columns14.full 8 (interleaved 1 T) tail) ∧
    ∀ u ∈ rows.toList, u.target.toE2 = (Columns14.full 8 (interleaved 1 T) tail).eval u.z.toE2 := by
  rw [First.send,transfer_eval,recode_eq,show 97*2^8 = (24832:Nat) from rfl,
    ← First.truncate hw a _ (highE tail)] at eq
  exact Columns14.unbatch 8 (by decide) (by decide) r t tail terms ss rows _ _ safe eq

end
end Trial.Entry.Opening.Trace
