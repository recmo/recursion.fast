import FrontBatch76

namespace Trial.Entry.Opening.Trace.Route.FirstBatch
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Packed674 Packed674.Wire BEEP
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine (frozenPrefix)
open Machine.Chain (drawsAt)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000

open Grid

variable {L seed xs : Log} {f : Proof} {s z y : NS} {ws : List Nat}

theorem record (tr : Grid.Trace L f s z ws) (h : Track L seed s.st) :
    ∃ xs : Log, Recorded f s z ws xs ∧ Track L (xs.reverse ++ seed) z.st := by
  induction tr generalizing seed with
  | nil => exact ⟨[],.nil,h⟩
  | rd nz bd _ ih =>
    obtain ⟨xs,r,t⟩ := ih h
    exact ⟨xs,.rd nz bd r,t⟩
  | @draw s z d ws cap mem _ ih =>
    obtain ⟨xs,r,t⟩ := ih (h.step cap mem)
    exact ⟨(Grid.query s,d)::xs,.draw r,by
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact t⟩

theorem Recorded.length (a : Recorded f s z ws xs) : xs.length = ws.count 0 := by
  induction a with
  | nil => simp
  | rd nz _ _ ih => simp [nz,ih]
  | draw _ ih => simp [ih]

theorem Recorded.unique (a : Recorded f s z ws xs) (b : Recorded f s y ws xs) : z = y := by
  induction a with
  | nil => cases b; rfl
  | rd nz _ _ ih =>
    cases b with
    | rd _ _ next => exact ih next
    | draw => exact (nz rfl).elim
  | draw _ ih =>
    cases b with
    | rd nz => exact (nz rfl).elim
    | draw next => exact ih next

def payload : Log → ByteArray
  | [] => .empty
  | (q,_)::tl => q.extract 32 q.size ++ payload tl

theorem Recorded.bytes (a : Recorded f s z ws xs) :
    payload xs ++ z.buf = s.buf ++ f.extract s.off (s.off+ws.sum) := by
  induction a with
  | nil => simp [payload]
  | @rd s z w ws xs nz bd _ ih =>
    rw [ih,pushRead]
    dsimp only
    rw [ByteArray.append_assoc,ByteArray.extract_append_extract,Nat.min_eq_left (by omega),
      Nat.max_eq_right (by omega),List.sum_cons,Nat.add_assoc]
  | @draw s z d ws xs _ ih =>
    have n : (digestBytes s.st).size = 32 := s.st.size_toArray
    rw [payload,ByteArray.append_assoc,ih,pushDraw,Grid.query]
    simp only [ByteArray.empty_append,List.sum_cons,Nat.zero_add]
    rw [ByteArray.size_append,ByteArray.extract_append_eq_right n.symm rfl]

theorem Recorded.end_buf (a : Recorded f s z ws xs) (empty : ws.getLast? = some 0) :
    z.buf = .empty := by
  induction a with
  | nil => cases empty
  | @rd s z w ws xs nz _ _ ih =>
    cases ws with
    | nil => exact (nz (Option.some.inj empty)).elim
    | cons => exact ih (by simpa using empty)
  | @draw s z d ws xs next ih =>
    cases ws with
    | nil => cases next; rfl
    | cons => exact ih (by simpa using empty)

theorem schedule_bytes :
    (Columns14.Internal.schedule.flatMap Grid.atoms).sum = 4432 ∧
    (Columns14.Internal.schedule.flatMap Grid.atoms).getLast? = some 0 := by decide +kernel

theorem packet (buf : ByteArray) (d : Digest) (len : f.size = Columns14.Internal.logicalSize)
    (a : Recorded f (start buf d) z (Columns14.Internal.schedule.flatMap Grid.atoms) xs) :
    payload xs = buf ++ f.extract 120 f.size := by
  have h := a.bytes
  rw [a.end_buf schedule_bytes.2,ByteArray.append_empty,schedule_bytes.1] at h
  rw [len]
  exact h

end
end Trial.Entry.Opening.Trace.Route.FirstBatch
