import SwitchBatch76

-- The switch query absorbs the row bytes. The preceding three
-- challenges supply their opening positions and Matching ties each
-- coordinate to the same log used to verify the openings.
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

open Machine.Chain (row_slices early_row absorbed_group)
variable {L t : Log} {c w u : Cursor} {l : Layer} {cs : Pairs} {ps : List Nat}
    {ss out : Array Sample} {root d s : Digest} {size : Nat} {r : FE2} {X : Coordinates}

def Matching (X : Coordinates) (L : Log) (l : Layer) :=
  ∀ (j : Fin (sites l)) (z : Nat), (l.point j.val).runLog L = some z → z = (X l j).toNat

theorem rowInputs_eq (early : (l == .last) = false) (log : Matching X L l)
    (ev : Auth.Evidence l root L cs #[] ps c ss out) :
    rowInputs l X cs ps (c.pi.extract c.k (c.k+ps.length*256)) ss = out ∧
    out.size ≤ ss.size + ps.length := by
  induction ev with
  | done => exact ⟨rfl,le_refl _⟩
  | @step p ps c rows out y row u read raw op rest ih =>
    have hp := op.1
    have hy := log ⟨p,hp⟩ _ read
    have hr := early_row early raw
    have pos := (readRow_offsets raw).1
    rw [rowBytes,early,ite_eq_right (by decide : ¬ false = true)] at pos
    obtain ⟨a,b⟩ := row_slices c.pi c.k ps.length
    rw [rowInputs,List.length_cons,a,b,dite_eq_left hp,← hy,← hr]
    rw [(readRow_state raw).2,pos] at ih
    refine ⟨ih.1,?_⟩
    have h := ih.2
    unfold collect at h
    split at h
    · rw [Array.size_push] at h; omega
    · omega

theorem draw_eq {nonce : ByteArray} (ne : l ≠ .last)
    (start : Track L t s) (len : t.length = drawIndex l)
    (run : (trialDraw l s nonce).runLog L = some (some (ps,d))) :
    ∃ h, Adds t h 3 ∧ Track L h d ∧ drawPos l h = ps := by
  unfold trialDraw at run
  split at run
  · next hn =>
    obtain ⟨a,ma,rest⟩ := Layer.query_inv run
    dsimp only at rest
    split at rest
    · obtain ⟨_,more,eq⟩ := bind_inv rest
      change some (some _) = some (some (ps,d)) at eq
      cases eq
      rw [ite_eq_right (show ¬(l == .last) = true by simp [ne]),morePositions] at more
      obtain ⟨b,mb,more⟩ := Layer.query_inv more
      rw [morePositions] at more
      obtain ⟨x,mx,more⟩ := Layer.query_inv more
      rw [morePositions,OProg.runLog] at more
      cases more
      have step := start.step (buf := nonce) (by
        rw [ByteArray.size_append,hn,show (digestBytes s).size = 32 from s.size_toArray]; decide) ma
      change (digestBytes a,b) ∈ L at mb
      change (digestBytes b,d) ∈ L at mx
      rw [show digestBytes a = digestBytes a ++ ByteArray.empty from ByteArray.append_empty.symm] at mb
      rw [show digestBytes b = digestBytes b ++ ByteArray.empty from ByteArray.append_empty.symm] at mx
      have cap (z : Digest) : (digestBytes z ++ ByteArray.empty).size ≤ queryCap := by
        rw [ByteArray.append_empty,show (digestBytes z).size = 32 from z.size_toArray]; decide
      have step' := step.step (cap a) mb
      have last := step'.step (cap b) mx
      refine ⟨_,((Adds.step _ _).trans (Adds.step _ _)).trans (Adds.step _ _),last,?_⟩
      rw [drawPos,← len]
      have da := ((Slot.head (digestBytes s ++ nonce) a t).next
        ((Adds.step _ (digestBytes a ++ ByteArray.empty,b)).trans
            (Adds.step _ (digestBytes b ++ ByteArray.empty,d)))).digest
      have db := ((Slot.head (digestBytes a ++ ByteArray.empty) b ((digestBytes s ++ nonce,a)::t)).next
        (Adds.step _ (digestBytes b ++ ByteArray.empty,d))).digest
      have dd := (Slot.head (digestBytes b ++ ByteArray.empty) d
        ((digestBytes a ++ ByteArray.empty,b)::(digestBytes s ++ nonce,a)::t)).digest
      simp only [List.length_cons] at db dd
      rw [da,db,dd]
      rfl
    · cases rest
  · cases run

theorem rows_replay (ne : l ≠ .last) (log : Matching X L l)
    (run : Success L (trialRows l root cs #[]) c (size,out) u)
    (grouped : Success L (group (9+queries l)) u r w)
    (empty : c.pending = .empty) (start : Track L t c.st) (len : t.length = drawIndex l) :
    let q := (groupSeg u w).query
    ∃ h, Adds t h 3 ∧ Track L h u.st ∧ rowInputs l X cs (drawPos l h) (absorbed q) #[] = out ∧
      out.size ≤ queries l ∧ q.size = 40 + queries l * 256 := by
  intro q
  obtain ⟨_,_,ps,d,read,draw,sz,opened⟩ := rows_trace run
  obtain ⟨_,rfl,_,rfl⟩ := take_raw read
  obtain ⟨h,g,stop,positions⟩ := draw_eq ne start len draw
  have early : (l == .last) = false := by simp [ne]
  have ev := (trialOpenRows_valid opened).2
  obtain ⟨rows,count⟩ := rowInputs_eq early log ev
  obtain ⟨_,k,buf⟩ := rows_buffer opened le_rfl (by simp [empty])
  obtain ⟨st,pi,_⟩ := rows_state opened
  dsimp only at rows count k buf st pi
  rw [rowBytes,early,ite_eq_right (by decide : ¬ false = true)] at k
  rw [early,ite_eq_right (by decide : ¬ false = true),k] at buf
  rw [st]
  refine ⟨h,g,stop,?_,by simpa only [sz,Array.size_empty,Nat.zero_add] using count,?_⟩
  · rw [positions,absorbed_group grouped,buf]; exact rows
  · have fit := (group_ok grouped).1
    rw [k,pi] at fit
    simp only [q,groupSeg,ByteArray.size_append,buf,ByteArray.size_extract,k,pi,
      show (digestBytes u.st).size = 32 from u.st.size_toArray]
    rw [← sz]
    omega

end
end Trial.Entry.Opening.Trace.Route.SwitchBatch
