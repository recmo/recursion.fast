import PackedBEEPGridTrace
import PackedBEEPGridRead

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V
open Machine
open LeanVM.Protocol.Compile hiding Proof Bytes Word
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

variable {L : Log} {raw : ByteArray} {s t z : NS} {ws vs : List Nat}

theorem Trace.split (h : Trace L raw s t (ws ++ vs)) :
    ∃ z, Trace L raw s z ws ∧ Trace L raw z t vs := by
  induction ws generalizing s with
  | nil => exact ⟨_,.nil,h⟩
  | cons w ws ih =>
    rw [List.cons_append] at h
    cases h with
    | rd nz bd next =>
      obtain ⟨_,a,b⟩ := ih next
      exact ⟨_,.rd nz bd a,b⟩
    | draw cap mem next =>
      obtain ⟨_,a,b⟩ := ih next
      exact ⟨_,.draw cap mem a,b⟩

theorem Trace.simple (h : Trace L raw s t ws) (initialFact : ∀ a ∈ s.acc, simpleNV a) :
    ∀ a ∈ t.acc, simpleNV a := by
  induction h with
  | nil => exact initialFact
  | rd _ _ _ ih => exact ih (List.forall_mem_cons.mpr ⟨trivial,initialFact⟩)
  | draw _ _ _ ih => exact ih (List.forall_mem_cons.mpr ⟨trivial,initialFact⟩)

def evs (raw : ByteArray) (s : NS) := s.acc.reverse.map (phaseEvent raw)

theorem bl_size (b : ByteArray) : (bl b).length = b.size := Array.length_toList

theorem Trace.chunks (h : Trace L raw s t ws) (ok : ws.all (· != 0)) :
    ∃ bs : ByteArray, t.st = s.st ∧ t.buf = s.buf ++ bs ∧
      evs raw t = evs raw s ++ reads ws (bl bs) := by
  induction h with
  | nil => exact ⟨.empty,rfl,by rw [ByteArray.append_empty],by simp [reads]⟩
  | draw _ _ _ _ => simp at ok
  | @rd a b w ws nz bd _ ih =>
    obtain ⟨bs,st,buf,eq⟩ := ih (Bool.and_eq_true_iff.mp ok).2
    let x := raw.extract a.off (a.off+w)
    have len : (bl x).length = w := by rw [bl_size,ByteArray.size_extract]; omega
    refine ⟨x ++ bs,st,?_,?_⟩
    · rw [buf,pushRead,← ByteArray.append_assoc]
    · rw [eq,bl_append,reads,← len,List.take_left,List.drop_left,len]
      simp only [evs,pushRead,List.reverse_cons,List.map_append,List.map_singleton,phaseEvent,x,
        bl_extract,Nat.add_sub_cancel_left,List.append_assoc,List.singleton_append]

theorem reads_values (ws : List Nat) (bs : List UInt8) :
    ∃ rs : List E, reads ws bs = rs.map Ev.read ∧ rs.length = ws.length := by
  induction ws generalizing bs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons w ws ih =>
    obtain ⟨rs,h,len⟩ := ih (bs.drop w)
    exact ⟨eOfBytes (bs.take w)::rs,by rw [reads,h];rfl,congrArg Nat.succ len⟩

end Packed674.BEEP.Grid
