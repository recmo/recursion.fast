import Returned76

namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset Polynomial
open Packed674 Columns14.Reader Packed674.Wire Packed674.BEEP Machine Machine.Future ProbePath
open Domain Trial.Entry.Opening.Trace.Auth Trial.Entry.Opening.Trace.Route
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

attribute [local irreducible] BEEP.projected First.projected Domain.select Auth.data Columns14.full Columns14.mix Route.message

def Handoff.clear (d : Handoff) (W : PolyWeight) (P : E2[X]) :=
  (fun _ => d.scalar.toE2) ∉ switchEvent (W P - d.claim.toE2) P d.all

variable {L : Log} {X : Coordinates} {s : Initial.Data} {target : FE2} {v : Pending}
  {a b : Pairs} {u : Sequence} {baseDispatch : Dispatch} {i j k : Fin L.length}

theorem Sequence.Observed.middle (h : u.Observed L s target v a b)
    (ok : Safe X (polynomials X) baseDispatch L)
    (r₁ : RootEntry .middle L u.j.next.1 j) (r₂ : RootEntry .last L u.k.next.1 k)
    {W : Weight}
    (prev : Returned L X .last (k.val+1) u.k (lastWeight W u.first u.mid u.d u.e) v.cs
      (terminalPoly (tailPoly v.high)))
    (safe : u.e.clear (BEEP.projected u.mid (midWeight W u.first u.d))
      (earlyPoly X .middle (L.take (k.val+1)) u.k.next u.e.high))
    (hr : ¬ Repeats 16 (X .middle))
    (events : ChartsLive L X .middle (fun p R => Later.issued (X .middle)
      (Auth.data .middle (L.take (j.val+1)) u.j.next.1)
      (midWeight W u.first u.d) u.j.target.toE2 .middle L p u.mid R)) :
    Returned L X .middle (j.val+1) u.j (midWeight W u.first u.d) b
      (earlyPoly X .middle (L.take (k.val+1)) u.k.next u.e.high) := by
  obtain ⟨step,_,_,_,_,_,auth,draw,seed,_⟩ := h.seen₁
  have bound := draw.early ok (by decide) r₁.atRoot seed r₂.atRoot
  have ht := congrArg PartialOpening.target step
  simp only [advanceClaim,ite_eq_right (by decide : ¬ (Layer.middle == Layer.first) = true)] at ht
  have eq := prev.2.1.1
  rw [ht] at eq
  have ignore : Columns14.IgnoresTail (97*2^4) (midWeight W u.first u.d) :=
    Columns14.switch_ignores (b := 11) (n := 1552) (by decide) (by decide) (u.first.projected W) u.d.scalar.toE2 u.d.all
  let T := Route.message X .last (L.take (k.val+1)) u.k.next.1 u.k.next.2
  obtain ⟨value,passes',rows⟩ := Columns14.lower_unbatch 4 (by decide) (by decide) 2
    u.mid (midWeight W u.first u.d) ignore T u.e.scalar u.e.claim (highFour u.e.high) u.j.terms u.e.samples u.e.rows safe eq
  obtain ⟨p,live,run⟩ := events
  have hd : (Columns14.full 4 (interleaved 2 T) (highFour u.e.high)).natDegree ≤ 1555 :=
    by unfold Columns14.full; exact Nat.le_sub_one_of_lt (Basis.message_lt (n := 1556) (by decide) (by decide) _)
  rw [← h.out₁] at passes'
  have res := Later.from_openings .middle (X .middle) _ _ u.mid h.mid auth bound
    (fun _ => rows) (by intro bad; cases bad) hr hd passes' (value.trans h.claim₁.symm) p live run
  rw [h.mid.2.1] at res
  unfold Returned Route.message
  exact res

theorem Sequence.Observed.initial (h : u.Observed L s target v a b)
    (ok : Safe X (polynomials X) baseDispatch L)
    (r₀ : RootEntry .first L s.cap i) (r₁ : RootEntry .middle L u.j.next.1 j)
    {W : Weight} (ignore : Columns14.IgnoresTail 24832 W)
    (prev : Returned L X .middle (j.val+1) u.j (midWeight W u.first u.d) b
      (earlyPoly X .middle (L.take (k.val+1)) u.k.next u.e.high))
    (safe : u.d.clear (u.first.projected W)
      (earlyPoly X .first (L.take (j.val+1)) u.j.next u.d.high))
    (hr : ¬ Repeats 16 (X .first))
    (events : ChartsLive L X .first (fun p R => First.issued (X .first)
      (Auth.data .first (L.take (i.val+1)) s.cap)
      W (u.beginAt s target v).target.toE2 L p u.first R)) :
    Returned L X .first (i.val+1) (u.beginAt s target v) W a
      (earlyPoly X .first (L.take (j.val+1)) u.j.next u.d.high) := by
  obtain ⟨step,_,_,_,_,_,auth,draw,seed,_⟩ := h.seen₀
  have bound := draw.early ok (by decide) (j := i) r₀.atRoot seed r₁.atRoot
  have ht := congrArg PartialOpening.target step
  simp only [advanceClaim,beq_self_eq_true,ite_true] at ht
  have eq := prev.2.1.1
  rw [ht] at eq
  let T := Route.message X .middle (L.take (j.val+1)) u.j.next.1 u.j.next.2
  obtain ⟨value,passes',rows⟩ := First.unbatch u.first W ignore T
    u.d.scalar u.d.claim (highFour u.d.high) (u.beginAt s target v).terms
    u.d.samples u.d.rows safe eq
  obtain ⟨p,live,run⟩ := events
  have hd : (Columns14.full 8 (interleaved 1 T) (highFour u.d.high)).natDegree ≤ 24837 :=
    by unfold Columns14.full; exact (Nat.le_sub_one_of_lt (Basis.message_lt (n := 24836) (by decide) (by decide) _)).trans (by decide)
  rw [← h.out₀] at passes'
  have res := First.from_openings (X .first) W _ u.first h.first auth bound
    rows hr hd passes' (value.trans h.claim₀.symm) p live run
  rw [h.first.2.1] at res
  unfold Returned Route.message
  exact res

end
end Trial.Entry.Opening.Trace
