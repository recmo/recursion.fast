import PackedExtChainTab

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

variable {L : Log} {v : Proof} {p : Nat} {s t u : Digest} {xs ys : List Span}

theorem first_match {q : ByteArray} {d : Digest} (unique : (L.map Prod.fst).Nodup)
    (log : (q,d) ∈ L) : (L.find? fun e => e.1 = q) = some (q,d) := by
  induction L with
  | nil => cases log
  | cons e L ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rw [List.find?_cons]
    rcases List.mem_cons.mp log with rfl|later
    · simp
    · have ne : e.1 ≠ q := fun he => unique.1 (List.mem_map.mpr ⟨_,later,he.symm⟩)
      simp [ne,ih unique.2 later]

def Fits (p : Nat) (xs : List Span) := ∀ i m, xs[i]? = some m → span (p+i) = m

theorem Fits.left (h : Fits p (xs ++ ys)) : Fits p xs := by
  intro i m hi
  apply h
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]

theorem Fits.right (h : Fits p (xs ++ ys)) : Fits (p + xs.length) ys := by
  intro i m hi
  rw [Nat.add_assoc]
  apply h
  rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem Fits.head {m : Span} (h : Fits p (m :: xs)) : span p = m := h 0 m rfl
theorem Fits.tail {m : Span} (h : Fits p (m :: xs)) : Fits (p+1) xs :=
  Fits.right (xs := [m]) h

theorem fits_all : Fits 0 schedule := by
  intro i m hi
  rw [span,Nat.zero_add,List.getD_eq_getElem?_getD,hi]; rfl

structure At (L : Log) (v : Proof) (p : Nat) (d : Digest) : Prop where
  unique : (L.map Prod.fst).Nodup
  pos : 0 < p
  answer : fmPrev (target v) zeroDL L p = some d

theorem At.step {m : Span} (a : At L v p s) (h : span p = m)
    (mem : (digestBytes s ++ piece v m,t) ∈ L) : At L v (p+1) t := by
  refine ⟨a.unique,by omega,?_⟩
  rw [fmPrev,fmAns_eq,a.answer,Option.bind_some,target,ite_eq_right a.pos.ne',h,first_match a.unique mem]
  rfl

def Route (L : Log) (v : Proof) (xs : List Span) (s t : Digest) : Prop :=
  ∀ p, Fits p xs → At L v p s → At L v (p+xs.length) t

theorem Route.empty : Route L v [] s s := fun _ _ h => h
theorem Route.one {m : Span} (mem : (digestBytes s ++ piece v m,t) ∈ L) :
    Route L v [m] s t := fun _ h a => a.step h.head mem

theorem Route.append (a : Route L v xs s t) (b : Route L v ys t u) : Route L v (xs ++ ys) s u := by
  intro p h e
  rw [List.length_append,← Nat.add_assoc]
  exact b _ h.right (a _ h.left e)

theorem Route.cons {m : Span} (mem : (digestBytes s ++ piece v m,t) ∈ L) (r : Route L v xs t u) :
    Route L v (m::xs) s u := (Route.one mem).append r

theorem piece_empty (v : Proof) (o : Nat) : piece v (o,0) = .empty := by simp [piece]

theorem Route.blank (o : Nat) (mem : (digestBytes s,t) ∈ L) : Route L v [(o,0)] s t :=
  Route.one (by simp only [piece_empty,ByteArray.append_empty]; exact mem)

theorem at_header {a st : Digest} (h : (L.map Prod.fst).Nodup) (first : (V.q0Q,a) ∈ L)
    (second : (digestBytes a ++ piece v (0,840),st) ∈ L)
    (atOne : span 1 = (0,840)) : At L v 2 st := by
  have one : At L v 1 a := by
    refine ⟨h,by decide,?_⟩
    rw [fmPrev,fmAns,target,ite_eq_left rfl,first_match h first]
    rfl
  exact one.step atOne second

end Packed674.Machine.Chain
