import OpeningTrace76Average

namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm6 Lvm6.Balanced Table Finset
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open _root_.Trial.Entry.Opening.Trace.Route
open Machine (Future Quiet Test Dispatch schedule selectTest chooseTest)
open Machine.Future (Plan)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
attribute [local irreducible] keys maskLimit

def points (u : Assignment keys) : Coordinates
  | .first => coordinates u 0
  | .middle => coordinates u 1
  | .last => coordinates u 2

theorem point_read (L : Log) (u : Assignment keys) (l : Layer) (i : Fin (sites l)) (z : Nat)
    (log : (l.point i.val).runLog L = some z) :
    z = (points (Table.complete L u) l i).toNat := by
  cases l
  · exact (logged_coordinate .first 0 rfl L u i z log).symm
  · exact (logged_coordinate .middle 1 rfl L u i z log).symm
  · exact (logged_coordinate .last 2 rfl L u i z log).symm

theorem points_choices (u : Assignment keys) (l : Layer)
    (hr : ¬ Repeats 16 (points u l)) : (Machine.Charts.choices (points u l)).card ≤ maskLimit u := by
  cases l
  · exact choices_le 0 hr
  · exact choices_le 1 hr
  · exact choices_le 2 hr

abbrev Ordinary := {t : Test // t.excess = 0 ∧ ∀ a, Away (t.run a)}

def skip : Ordinary := ⟨Test.skip,rfl,fun _ => True.intro⟩

theorem follow_away {n : Nat} (A : Finset (Future.Draw n)) (d : Digest) :
    Away (Future.follow A d) := by
  induction n generalizing d with
  | zero => rw [Future.follow,Away]; trivial
  | succ n ih => rw [Future.follow,Away]; exact ⟨digest_away _,fun a => ih _ a⟩

def fields {n : Nat} (price : Nat) (bad : Finset (Fin (n+1) → LeanVM.Parameters.E2))
    (h : bad.card * 2^128 ≤ price * (2^128)^(n+1)) : Ordinary :=
  ⟨Test.fields price bad h,rfl,fun a => follow_away _ a⟩

theorem more_away (l : Layer) (bad : List Nat → Prop) (n : Nat) (d : Digest) (ps : List Nat) :
    Away (Draw.more l bad n d ps) := by
  induction n generalizing d ps with
  | zero => rw [Draw.more,Away]; trivial
  | succ n ih =>
    rw [Draw.more,Away]
    exact ⟨digest_away d,fun a => ih _ _⟩

theorem draw_away (x : Coordinates) (p : DrawPoly) (l : Layer) (pre t : Log) (a : Digest) :
    Away ((Route.drawTest x p l pre t).run a) := by
  unfold Route.drawTest Auth.test Draw.priced
  dsimp only
  split
  all_goals
    change Away (Draw.drawFuture _ _ a)
    rw [Draw.drawFuture]
    split
    · exact more_away ..
    · rw [Away]; trivial

end
end Packed674.Opening76Domain
