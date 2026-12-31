import OpeningTrace76Past

namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Packed674 Packed674.BEEP
open Packed674.Machine (Test Dispatch schedule)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

structure Track (L t : Log) (s : Digest) : Prop where
  atQuery : ∀ {buf : ByteArray}, (digestBytes s ++ buf).size ≤ queryCap →
    History L (digestBytes s ++ buf) t

structure Adds (t u : Log) (n : Nat) : Prop where
  len : u.length = t.length + n
  sub : t.reverse <+: u.reverse

def Slot (t : Log) (i : Nat) (q : ByteArray) (d : Digest) := t.reverse[i]? = some (q,d)

variable {L t u v : Log} {n m i : Nat} {s d : Digest} {q : ByteArray}

theorem Adds.refl (t : Log) : Adds t t 0 := ⟨rfl,List.prefix_refl _⟩

theorem Adds.step (t : Log) (e : ByteArray × Digest) : Adds t (e::t) 1 :=
  ⟨rfl,by rw [List.reverse_cons]; exact List.prefix_append _ _⟩

theorem Adds.trans (h : Adds t u n) (k : Adds u v m) : Adds t v (n+m) :=
  ⟨by rw [k.len,h.len,Nat.add_assoc],h.sub.trans k.sub⟩

theorem Slot.next (a : Slot t i q d) (h : Adds t u n) : Slot u i q d := by
  obtain ⟨r,eq⟩ := h.sub
  have lt := (List.getElem?_eq_some_iff.mp a).choose
  rwa [Slot,← eq,List.getElem?_append_left lt]

theorem Slot.head (q : ByteArray) (d : Digest) (t : Log) : Slot ((q,d)::t) t.length q d := by
  rw [Slot,List.reverse_cons,List.getElem?_append_right (by simp)]
  simp

theorem Slot.mem (a : Slot t i q d) : (q,d) ∈ t :=
  List.mem_reverse.mp (List.mem_of_getElem? a)

theorem History.sub (h : History L q t) : ∀ e ∈ t, e ∈ L := by
  induction h with
  | start mem _ _ => simpa only [List.mem_singleton,forall_eq] using mem
  | next past mem _ ih => simpa only [List.forall_mem_cons] using And.intro mem ih

theorem History.step (h : History L q t) (mem : (q,d) ∈ L) :
    Track L ((q,d)::t) d := ⟨fun cap => .next h mem cap⟩

theorem Track.step {buf : ByteArray} (h : Track L t s)
    (cap : (digestBytes s ++ buf).size ≤ queryCap)
    (mem : (digestBytes s ++ buf,d) ∈ L) : Track L ((digestBytes s ++ buf,d)::t) d :=
  (h.atQuery cap).step mem

theorem trail_adds {x : Machine.Future.Draw n} : Adds t (trail q t x) n := by
  induction n generalizing q t with
  | zero => exact Adds.refl _
  | succ n ih =>
    rw [trail]
    conv => rhs; rw [Nat.add_comm]
    exact (Adds.step _ _).trans ih

theorem trail_slot {x : Machine.Future.Draw (n+1)} : Slot (trail q t x) t.length q (x 0) := by
  rw [trail]
  exact (Slot.head _ _ _).next trail_adds

theorem History.finish {x : Machine.Future.Draw (n+1)} (h : History L q t)
    (run : Finish L q d x) : Track L (trail q t x) d := by
  induction n generalizing q t with
  | zero =>
    rw [Finish,Finish] at run
    have eq := run.2
    have same := (Packed674.Machine.previous_eq (x := ByteArray.empty) (y := ByteArray.empty)
      (by rw [ByteArray.append_empty,ByteArray.append_empty]; exact eq :
        digestBytes (x 0) ++ ByteArray.empty = digestBytes d ++ ByteArray.empty)).1
    rw [trail,trail,← same]
    exact h.step run.1
  | succ n ih =>
    rw [Finish] at run
    rw [trail]
    refine ih ?_ run.2
    have cap : (digestBytes (x 0) ++ ByteArray.empty).size ≤ queryCap := by
      rw [ByteArray.append_empty,show (digestBytes (x 0)).size = 32 from (x 0).size_toArray]
      decide
    simpa only [ByteArray.append_empty] using ((h.step run.1).atQuery cap)

theorem History.fields {s : BEEP.Segment (n+1)} (h : History L s.query t)
    (clean : ¬FullBad L) (f : Dispatch) (price : Nat) (bad : Finset (Fin (n+1) → LeanVM.Parameters.E2))
    (bound : bad.card * 2^128 ≤ price * (2^128)^(n+1))
    (fixed : ∀ pre tail, L = (pre ++ [(s.query,s.draw 0)]) ++ tail →
      (f pre s.query t).run = (Test.fields price bad bound).run) :
    s.Assigned L (schedule (dispatch f)) price bad := by
  intro pre tail eq
  obtain ⟨ne,issue⟩ := h.issued clean f eq
  exact ⟨ne,(congrArg Test.run issue).trans (fixed pre tail eq)⟩

end
end Trial.Entry.Opening.Trace.Route
