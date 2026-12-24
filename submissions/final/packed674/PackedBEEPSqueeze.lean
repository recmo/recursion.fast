import PackedBEEPSequence

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive
open Machine.Future
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option maxRecDepth 6000
set_option maxHeartbeats 650000

variable {L : Log} {c t : Wire.Cursor}

def squeezeStep (_ : Nat) (ws : Array FE2) : Wire.Read (ForInStep (Array FE2)) := do
  let d ← Wire.advance
  return .yield (ws.push (readE ⟨d.toArray⟩ 0))

def consDraw {n : Nat} (d : Digest) (x : Draw n) : Draw (n+1) :=
  Fin.cons (α := fun _ => Digest) d x

theorem record_cons {n : Nat} {q : ByteArray} {d : Digest} {x : Draw n}
    (mem : (q,d) ∈ L) (rest : Recorded L (digestBytes d) x) :
    Recorded L q (consDraw d x) := by
  rw [Recorded,consDraw,Fin.cons_zero,Fin.tail_cons]
  exact ⟨mem,rest⟩

def val (d : Digest) := readE ⟨d.toArray⟩ 0

def Finish (L : Log) (q : ByteArray) (endState : Digest) : {n : Nat} → Draw n → Prop
  | 0,_ => q = digestBytes endState
  | _+1,x => (q,x 0) ∈ L ∧ Finish L (digestBytes (x 0)) endState (Fin.tail x)

theorem finish_cons {n : Nat} {q : ByteArray} {d e : Digest} {x : Draw n}
    (mem : (q,d) ∈ L) (rest : Finish L (digestBytes d) e x) :
    Finish L q e (consDraw d x) := by
  rw [Finish,consDraw,Fin.cons_zero,Fin.tail_cons]
  exact ⟨mem,rest⟩

theorem Finish.record {n : Nat} {q : ByteArray} {e : Digest} {x : Draw n}
    (h : Finish L q e x) : Recorded L q x := by
  induction n generalizing q with
  | zero => rw [Recorded]; trivial
  | succ n ih =>
    rw [Finish] at h
    rw [Recorded]
    exact ⟨h.1,ih h.2⟩

theorem squeeze (xs : List Nat) (init out : Array FE2) (empty : c.pending = .empty)
    (h : Wire.Success L (forIn xs init squeezeStep) c out t) :
    ∃ ds : Draw xs.length, Finish L (digestBytes c.st) t.st ds ∧ t.pending = .empty ∧
      out.toList = init.toList ++ List.ofFn (val ∘ ds) := by
  induction xs generalizing c init with
  | nil =>
    rw [List.forIn_nil] at h
    obtain ⟨rfl,rfl⟩ := Wire.pure_ok h
    exact ⟨Fin.elim0,rfl,empty,by simp⟩
  | cons j xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨y,v,hv,rest⟩ := Wire.success_bind h
    unfold squeezeStep at hv
    obtain ⟨d,u,hd,ret⟩ := Wire.success_bind hv
    obtain ⟨rfl,rfl⟩ := Wire.pure_ok ret
    obtain ⟨mem,rfl⟩ := Wire.advance_ok hd
    rw [empty,ByteArray.append_empty] at mem
    obtain ⟨ds,fin,emp,vals⟩ := ih _ rfl rest
    refine ⟨consDraw d ds,finish_cons mem fin,emp,?_⟩
    rw [vals,Array.toList_push,List.append_assoc,List.singleton_append,List.ofFn_succ]
    simp [consDraw,val,Function.comp_def]

theorem sample {n : Nat} {z : FE2} {s : Packed674.Sample}
    (empty : c.pending = .empty) (h : Wire.Success L (Wire.sample z n) c s t) :
    ∃ ds : Draw n, Finish L (digestBytes c.st) t.st ds ∧ t.pending = .empty ∧
      s.z = z ∧ s.weights = List.ofFn (val ∘ ds) ∧ s.target = 0 := by
  unfold Wire.sample at h
  obtain ⟨ws,u,loop,ret⟩ := Wire.success_bind h
  obtain ⟨rfl,rfl⟩ := Wire.pure_ok ret
  change Wire.Success L (forIn [:n] #[] squeezeStep) c ws t at loop
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  have aux (xs : List Nat) (len : xs.length = n)
      (hh : Wire.Success L (forIn xs #[] squeezeStep) c ws t) :
      ∃ ds : Draw n, Finish L (digestBytes c.st) t.st ds ∧ t.pending = .empty ∧
        ws.toList = List.ofFn (val ∘ ds) := by
    subst n
    simpa using squeeze xs #[] ws empty hh
  obtain ⟨ds,fin,emp,vals⟩ := aux _ (by simp [Std.Legacy.Range.size]) loop
  exact ⟨ds,fin,emp,rfl,vals,rfl⟩

end Packed674.BEEP
