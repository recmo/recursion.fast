import OpeningTrace76RowsTrack

namespace Trial.Entry.Opening.Trace.Route
open Lvm6.CompactB
open RecursionFast Lvm Packed674 Packed674.Wire BEEP
open Packed674.Machine.Chain (queryAt drawsAt samplesAt seedBuffer)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

def highAt (l : Layer) (t : Log) := (queryAt t (seedIndex l)).extract 32 96

structure SeedView (l : Layer) (t : Log) (high : ByteArray)
    (initial : Digest × Array Packed674.Sample) : Prop where
  slot : SeedSlot l t initial.1
  highEq : highAt l t = high
  samples : samplesAt t (seedIndex l) = initial.2

variable {L t u : Log} {n i : Nat} {q : ByteArray} {d : Digest} {l : Layer}

theorem Slot.query (h : Slot t i q d) : queryAt t i = q := by
  rw [queryAt,h,Option.getD_some]

theorem trail_draws {x : Machine.Future.Draw n} (g : Adds (trail q t x) u i) :
    drawsAt u t.length n = x := by
  induction n generalizing q t with
  | zero => exact funext fun j => Fin.elim0 j
  | succ n ih =>
    have a := (trail_slot.next g).digest
    rw [trail] at g
    have b := ih g
    funext j
    cases j using Fin.cases with
    | zero => exact a
    | succ j =>
      have e := congrFun b j
      simp only [drawsAt,List.length_cons,Fin.tail] at e
      simp only [drawsAt,Fin.val_succ,show t.length+(j.val+1) = t.length+1+j.val by omega]
      exact e

theorem seed_view {initial : Digest × Array Packed674.Sample} {c w e : Cursor}
    (h : Success L (trialSeed l) c initial w)
    (a : Success L advance w d e) (start : Track L t c.st)
    (len : t.length = seedIndex l) (size : c.pending.size = 64) :
    ∃ v, Adds t v 31 ∧ Track L v e.st ∧ e.pending = .empty ∧ SeedView l v c.pending initial := by
  obtain ⟨fit,eq,sz⟩ := later_size h
  obtain ⟨seg,_,key,fin,samples,_⟩ := later h
  have cap : (Wire.seedQuery c).size ≤ queryCap := by
    simp only [Wire.seedQuery,ByteArray.size_append,ByteArray.size_extract,size,
      show (digestBytes c.st).size = 32 from c.st.size_toArray]
    unfold queryCap
    omega
  have hist : History L seg.query t := by rw [key]; exact start.atQuery cap
  obtain ⟨mem,rfl⟩ := advance_ok a
  have cap₂ : (digestBytes w.st ++ w.pending).size ≤ queryCap := by
    rw [ByteArray.size_append,sz,show (digestBytes w.st).size = 32 from w.st.size_toArray]
    decide
  let past := trail seg.query t seg.draw
  let g := Adds.step past (digestBytes w.st ++ w.pending,d)
  have read : Slot ((digestBytes w.st ++ w.pending,d)::past) (seedIndex l)
      seg.query (seg.draw 0) := by rw [← len]; exact trail_slot.next g
  refine ⟨_,trail_adds.trans g,(hist.finish fin).step cap₂ mem,rfl,?_,?_,?_⟩
  · refine ⟨seg.query,seg.draw 0,read,?_,?_⟩
    · rw [key,eq,seed_suffix c fit]
    · rw [key,eq]; exact seed_window c fit cap
  · have hs : (digestBytes c.st).size = 32 := c.st.size_toArray
    rw [highAt,read.query,key,Wire.seedQuery,ByteArray.extract_append_right_exact _ _ _ _ hs.le,hs]
    change ((c.pending ++ _) ++ _).extract 0 64 = _
    rw [ByteArray.extract_append_left_exact _ _ _ _ (by rw [ByteArray.size_append]; omega),
      ByteArray.extract_append_left_exact _ _ _ _ size.ge,← size,ByteArray.extract_zero_size]
  · have hs : (digestBytes w.st).size = 32 := w.st.size_toArray
    have length : past.length = t.length+30 := trail_adds.len
    rw [samplesAt,← len,trail_draws g,samples,seedBuffer,← length]
    have z := Slot.head (digestBytes w.st ++ w.pending) d past
    rw [z,Option.getD_some]
    dsimp only
    rw [ByteArray.extract_append_right_exact _ _ _ _ hs.le,hs]
    change seedSamples _ (w.pending.extract 0 96) = _
    rw [← sz,ByteArray.extract_zero_size]

end
end Trial.Entry.Opening.Trace.Route
