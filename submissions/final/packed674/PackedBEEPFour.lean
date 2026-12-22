import PackedBEEPCut

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

structure Four where
  a : Round 4
  b : Round 3
  c : Round 2
  d : Round 0

def summary (b : Block) : Four := ⟨b.first,b.second,b.third,b.last⟩

def Four.eval (f : Four) (init : E2) :=
  let step := fun {n : Nat} (e : Round n) σ => e.data.next σ (e.a.toE2,e.b.toE2)
  step f.d (step f.c (step f.b (step f.a init)))

def Four.project (f : Four) (W : Weight) : PolyWeight :=
  (foldFn (foldFn (foldFn (foldFn W f.a.a.toE2) f.b.a.toE2) f.c.a.toE2)
    f.d.a.toE2).comp constantTuple

def blockLog (b : Block) (t : Log) : Log :=
  let go := fun {n : Nat} (r : Round n) t => trail r.segment.query t r.segment.draw
  go b.last (go b.third (go b.second (go b.first t)))

def replayFour (t : Log) (ss : List Packed674.Sample) : Four :=
  let d := behind 2 t
  let c := behind 4 d.2
  let b := behind 5 c.2
  let a := behind 6 b.2
  let r := BEEP.restore 0 ss a.1
  let s := BEEP.restore 1 (r.out ++ [r.fresh (BEEP.pending 1 b.1.query)]) b.1
  let u := BEEP.restore 2 (s.out ++ [s.fresh (BEEP.pending 2 c.1.query)]) c.1
  let v := BEEP.restore 3 (u.out ++ [u.fresh (BEEP.pending 3 d.1.query)]) d.1
  ⟨r,s,u,v⟩

variable {L t : Log} {k : Fin 3} {b : Block} {st : Wire.State} {c u : Cursor}
    {ss : Array Packed674.Sample} {y : FE2}

theorem replayFour_eq (layout : b.Layout L c u ss) :
    replayFour (blockLog b t) b.first.data.cs = summary b := by
  obtain ⟨i,j,l,ss₁,ss₂,ss₃,r₀,r₁,r₂,r₃,_,_,_,_,e₁,e₂,e₃⟩ := layout
  simp only [replayFour,blockLog,behind_trail,r₀.restores,r₁.decode.1,r₂.decode.1,r₃.decode.1,
    ← e₁,← e₂,← e₃,r₁.restores,r₂.restores,r₃.restores]
  rfl

theorem blockLog_history (layout : b.Layout L c u ss) (hist : History L b.first.segment.query t) :
    History L (digestBytes u.st) (blockLog b t) := by
  obtain ⟨i,j,l,ss₁,ss₂,ss₃,r₀,r₁,r₂,r₃,i16,j16,l16,_⟩ := layout
  have h₁ := r₁.later i16 (by decide) (prev := b.first.segment) r₀.finish hist
  have h₂ := r₂.later j16 (by decide) (prev := b.second.segment) r₁.finish h₁
  have h₃ := r₃.later l16 (by decide) (prev := b.third.segment) r₂.finish h₂
  have cap : (digestBytes u.st ++ ByteArray.empty).size ≤ queryCap := by
    rw [ByteArray.append_empty,show (digestBytes u.st).size = 32 from u.st.size_toArray]; decide
  simpa only [ByteArray.append_empty,blockLog] using r₃.finish.history h₃ cap (by decide)

end
end Packed674.Machine.Chain
