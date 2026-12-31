import OpeningTrace76Feed

namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open Opening76Domain (Ordinary fields)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
attribute [local irreducible] gridSpan Columns14.Internal.schedule

variable {n m k : Nat} (D : Fin n ↪ E2) {l : Layer} (d A : Nat)
    {a : Round 4} {b : Round 3} {c : Round k} {r : Round 0}
    {L t : Log} {root : Digest} (s : State n 4)

theorem read1 (h : Placed L l t root a b c r) :
    feed1 D l d A (s,a.data.cs) b.segment.query (extendRound t a) =
      (First.after D d (A+1) s a,b.data.cs) := by
  rw [feed1,next_feed D l d A h.p₀,h.link₀]

theorem read2 (h : Placed L l t root a b c r) :
    feed2 D l d A (s,a.data.cs) c.segment.query (extendRound (extendRound t a) b) =
      (First.after D d (A+2) (First.after D d (A+1) s a) b,c.data.cs) := by
  unfold feed2
  rw [show behind 5 (extendRound (extendRound t a) b) = (b.segment,extendRound t a) from behind_trail b.segment _]
  simp only [read1 D d A s h,next_feed D l d A h.p₁,← h.link₁]

theorem readFirst3 {c : Round 0} (h : Placed L .first t root a b c r)
    (link : r.data.cs = c.out) :
    feed3 D .first d A (s,a.data.cs) r.segment.query
        (extendRound (extendRound (extendRound t a) b) c) =
      (First.after D d (A+3) (First.after D d (A+2) (First.after D d (A+1) s a) b) c,r.data.cs) := by
  unfold feed3
  rw [ite_eq_left rfl,
    show behind 2 (extendRound (extendRound (extendRound t a) b) c) =
      (c.segment,extendRound (extendRound t a) b) from behind_trail c.segment _]
  simp only [read2 D d A s h,priorRound_eq .first h.p₂,link]

theorem readLater3 {c : Round 2} (h : Placed L l t root a b c r) (ne : l ≠ .first)
    (link : r.data.cs = c.out ++ [c.fresh (BEEP.pending (count l 3-6) r.segment.query)]) :
    feed3 D l d A (s,a.data.cs) r.segment.query
        (extendRound (extendRound (extendRound t a) b) c) =
      (First.after D d (A+3) (First.after D d (A+2) (First.after D d (A+1) s a) b) c,r.data.cs) := by
  unfold feed3
  rw [ite_eq_right ne,
    show behind 4 (extendRound (extendRound (extendRound t a) b) c) =
      (c.segment,extendRound (extendRound t a) b) from behind_trail c.segment _]
  simp only [read2 D d A s h,next_feed D l d A h.p₂,link]

end
end Trial.Entry.Opening.Trace.Route
