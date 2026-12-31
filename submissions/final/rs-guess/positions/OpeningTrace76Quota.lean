import OpeningTrace76Draw

-- A draw event can depend only on the prefix at the paid ticket.
-- H accounts for the separately priced exceptional indices.
namespace Trial.Entry.Opening.Trace.Draw
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Packed674 Machine
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

def priced (l : Layer) (H : Nat) (S : Finset Nat) : Test :=
  if h : S.card ≤ allowance l + H then drawTest l H S h
  else drawTest l H ∅ (by simp)

theorem priced_excess (l : Layer) (H : Nat) (S : Finset Nat) :
    (priced l H S).excess = charge l H := by unfold priced; split <;> rfl

theorem quota {l : Layer} {pre tail : Log} {a state last : Digest} {nonce : ByteArray}
    {ps : List Nat} {n : Nat} {S : Finset (Fin n)} {extraSet : Finset Nat} {H : Nat}
    (small : extraSet.card ≤ H)
    (clean : ¬FullBad ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail))
    (draw : (trialDraw l state nonce).runLog ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail) =
      some (some (ps,last)))
    (covered : ∀ j ∈ ps, j ∈ S.image Fin.val ∪ extraSet)
    {p : Future.Plan} (ne : pre ≠ [])
    (issued : p.issue pre (digestBytes state ++ nonce) =
      (priced l H (S.image Fin.val ∪ extraSet)).run)
    (live : (Future.book p ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail)).failed = false) :
    agreement l + 21 ≤ S.card := by
  by_contra! h
  have low : (S.image Fin.val ∪ extraSet).card ≤ allowance l + H := by
    have := card_union_le (S.image Fin.val) extraSet
    have : (S.image Fin.val).card ≤ S.card := card_image_le
    unfold allowance
    omega
  have safeDraw := Future.safe ne live
  rw [issued,priced,dite_eq_left low] at safeDraw
  change Future.hit (Future.run (drawFuture l (S.image Fin.val ∪ extraSet) a) tail) = false at safeDraw
  rw [draw_run _ clean rfl draw,Future.hit] at safeDraw
  exact of_decide_eq_false safeDraw covered

end
end Trial.Entry.Opening.Trace.Draw
