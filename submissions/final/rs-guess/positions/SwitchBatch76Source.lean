import SwitchBatch76Clear

-- Binding the starting claim uses the same public positions and grid
-- transcript as the first batch. All reads survive log extension.
namespace Trial.Entry.Opening.Trace.Route.SwitchBatch
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
attribute [local irreducible] gridSpan Columns14.Internal.schedule

open Public
attribute [local irreducible] message BEEP.projected First.projected Machine.frozenPrefix
  Public.allTerms FirstBatch.Fits input earlyPoly project Columns14.mix Capture.target
  Capture.shared DynamicMatrix.evaluate

variable {L t h : Log} {a w : Cursor} {X : Coordinates} {vk stmt : Digest} {pi : Proof}
    {template : Checked} {base : Dispatch} {d : Record76 L} {n : Nat}

def clOf (stmt : Digest) (d : Record76 L) : FirstBatch.Claim :=
  ⟨d.r,Capture.target stmt d.f d.r,d.s.cap,d.s.samples⟩

def init (stmt : Digest) (d : Record76 L) :=
  d.u.beginAt d.s (Capture.target stmt d.f d.r) d.v

def initial (stmt : Digest) (d : Record76 L) : Prior :=
  ⟨d.weight,(init stmt d).target,(init stmt d).next.2⟩

def middle (d : Record76 L) : Prior :=
  ⟨midWeight d.weight d.u.first d.u.d,d.u.j.target,d.u.j.next.2⟩

structure Source (vk stmt : Digest) (template : Checked) (d : Record76 L) (t : Log) : Prop where
  fits : ∀ {q : ByteArray} {h : Log} {n : Nat} {pre tail : Log} {y : Digest},
    Adds t h n → History L q h → L = (pre ++ [(q,y)]) ++ tail →
      FirstBatch.Fits vk template.val pre (cut h (37+gridSpan)) (clOf stmt d)
  first : ∀ {h : Log} {n : Nat}, Adds t h n → firstPrior (clOf stmt d) h = initial stmt d

theorem source (ok : d.Valid template vk stmt pi) (clean : ¬FullBad L)
    (read : Success L (takeBytes 48) (initialCursor d.o d.z.st) d.u.answers a)
    (run : Success L (group 4) a d.v.eq.lambda w) :
    ∃ t, Source vk stmt template d t ∧ Track L t w.st ∧ t.length = blockIndex .first ∧
      w.pending = .empty := by
  obtain ⟨size,st,payload⟩ := FirstBatch.query_read read run
  obtain ⟨u,len,track,_,⟨b,anchor⟩,ready⟩ := FirstBatch.prior ok.prefixOk ok.hdr ok.grid ok.cap
  rw [← st] at track
  have hist : History L (groupSeg a w).query u := track.atQuery (by
    change (groupSeg a w).query.size ≤ queryCap
    rw [size]; decide)
  obtain ⟨_,mem,_,_,_,_,empty⟩ := group_ok run
  refine ⟨post u a w,⟨?_,?_⟩,hist.step mem,?_,empty⟩
  · intro q h n pre tail y add past eq
    have g := (post_add u a w).trans add
    rw [cut_eq g len]
    exact ready _ (FirstBatch.ready_at clean eq ok.prefixOk past (anchor.next g))
  · intro h n add
    obtain ⟨key,value⟩ := post_read run add len
    simp only [firstPrior,key,value,payload]
    rfl
  · rw [(post_add u a w).len,len]
    rfl

theorem nextPrior_eq (ok : d.Valid template vk stmt pi) :
    nextPrior (exactInput (d.u.first.projected d.weight) d.u.d) d.u.d.high d.u.d.scalar
      d.u.j.next.2 = middle d := by
  have eq := congrArg PartialOpening.target ok.blocks.seen₀.1
  have y : pack d.u.d.claim.toE2 = d.u.d.claim :=
    Function.leftInverse_invFun FE2.toE2_injective _
  simp only [nextPrior,exactInput,y,middle,eq]
  rfl

theorem middle_eq (ok : d.Valid template vk stmt pi)
    (e : Posted L t .first X (init stmt d) d.u.j d.a d.u.d a w)
    (first : firstPrior (clOf stmt d) h = initial stmt d) (g : Adds (post t a w) h n) :
    prior .middle X (clOf stmt d) h = middle d := by
  obtain ⟨key,value⟩ := post_read e.run g e.len
  have cut := cut_eq ((post_add _ _ _).trans g) e.len
  have act : input .first X (initial stmt d) (groupSeg a w).query t =
      exactInput (d.u.first.projected d.weight) d.u.d := by
    rw [initial,e.exact,← ok.blocks.first.2.2.1,first_project]
  have high : highAt .middle (t.drop 3) = d.u.d.high := e.seed.highEq
  have samples : samplesAt (t.drop 3) (seedIndex .middle) = d.u.j.next.2 := e.seed.samples
  simp only [prior,first,ite_eq_right (by decide : ¬ (Layer.middle == Layer.first) = true),
    cut,key,value,act,high,samples,nextPrior_eq ok]

end
end Trial.Entry.Opening.Trace.Route.SwitchBatch
