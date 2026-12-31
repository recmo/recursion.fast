import OpeningTrace76Pulse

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

def atRound (l : Layer) (j : Fin 4) :=
  blockIndex l + ![0,6,11,if l == .first then 13 else 15] j

def Posted (L : Log) (l : Layer) (t : Log) (f : Dispatch)
    (pulse : ByteArray → Log → Fin 4 → Ordinary) : Prop :=
  ∀ (j : Fin 4) {h : Log} {n : Nat} {q : ByteArray} {pre tail : Log} {a : Digest},
    Adds t h n → h.length = atRound l j → History L q h → 40 < q.size → q.size % 8 = 0 →
    L = (pre ++ [(q,a)]) ++ tail → f pre q h = (pulse q h j).val

variable {L t h : Log} {l : Layer} {f : Dispatch} {n k : Nat} {j : Fin 4}
    {r : Round k} {pulse : ByteArray → Log → Fin 4 → Ordinary} {root : Digest}

theorem posted_round (clean : ¬FullBad L) (post : Posted L l t f pulse)
    (here : RoundPlace L l h j.val r) (more : Adds t h n) (len : h.length = atRound l j)
    (price : Nat) (bad : Finset (Fin (k+2) → E2))
    (eq : (pulse r.segment.query h j).val.run = vector (fieldEvent price bad)) :
    r.segment.Assigned L (Machine.schedule (dispatch f)) price bad := by
  intro pre tail log
  obtain ⟨ne,issue⟩ := here.prior.issued clean f log
  rw [post j more len here.prior here.large here.aligned log] at issue
  exact ⟨ne,(congrArg Machine.Test.run issue).trans eq⟩

theorem added (t : Log) {k : Nat} (e : Round k) : Adds t (extendRound t e) (k+2) :=
  trail_adds

theorem extended (t : Log) {k : Nat} (e : Round k) :
    (extendRound t e).length = t.length+(k+2) := (added t e).len

end
end Trial.Entry.Opening.Trace.Route
