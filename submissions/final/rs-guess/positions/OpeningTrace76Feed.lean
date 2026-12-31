import OpeningTrace76Placed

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

abbrev Feed (n m : Nat) := State n m × List Sample

variable {n m k : Nat} (D : Fin n ↪ E2) (l : Layer) (d A : Nat)

def priorRound (k j : Nat) (a : Feed n m) (t : Log) : Round k :=
  BEEP.restore (count l j-6) a.2 (behind (k+2) t).1

def nextFeed (k j : Nat) (a : Feed n (m+1)) (q : ByteArray) (t : Log) : Feed n m :=
  let r := priorRound l (k+2) j a t
  (First.after D d (A+j+1) a.1 r,r.out ++ [r.fresh (BEEP.pending (count l (j+1)-6) q)])

def feed1 (a : Feed n 4) (q : ByteArray) (t : Log) : Feed n 3 := nextFeed D l d A 2 0 a q t

def feed2 (a : Feed n 4) (q : ByteArray) (t : Log) : Feed n 2 :=
  let z := behind 5 t
  nextFeed D l d A 1 1 (feed1 D l d A a z.1.query z.2) q t

def feed3 (a : Feed n 4) (q : ByteArray) (t : Log) : Feed n 1 :=
  if l = .first then
    let z := behind 2 t
    let b := feed2 D l d A a z.1.query z.2
    let r := priorRound l 0 2 b t
    (First.after D d (A+3) b.1 r,r.out)
  else
    let z := behind 4 t
    nextFeed D l d A 0 2 (feed2 D l d A a z.1.query z.2) q t

def roundData (j : Nat) (cs : List Sample) (q : ByteArray) :=
  BEEP.data cs.toArray (BEEP.payload (count l j-6) q)

variable {L t : Log} {j : Nat} {e : Round k}

theorem roundData_eq (h : RoundPlace L l t j e) :
    roundData l j e.data.cs e.segment.query = e.data :=
  congrArg Round.data h.restore

theorem priorRound_eq (h : RoundPlace L l t j e) (s : State n m) :
    priorRound l k j (s,e.data.cs) (extendRound t e) = e := by
  unfold priorRound extendRound
  rw [behind_trail]
  exact h.restore

theorem next_feed {r : Round (k+2)} (h : RoundPlace L l t j r)
    (s : State n (m+1)) (q : ByteArray) :
    nextFeed D l d A k j (s,r.data.cs) q (extendRound t r) =
      (First.after D d (A+j+1) s r,r.out ++ [r.fresh (BEEP.pending (count l (j+1)-6) q)]) := by
  simp only [nextFeed,priorRound_eq l h]

end
end Trial.Entry.Opening.Trace.Route
