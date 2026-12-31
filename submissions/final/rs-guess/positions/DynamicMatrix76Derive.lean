import DynamicMatrix76Recover

namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

-- Reference construction. Instructions are sourced from the child program.
-- Untrusted hints can label a coefficient or route as symbolic only when
-- resolving that label reconstructs the complete source entry.
def key (e : EntT) := (e.o,e.x,e.y,e.c)

theorem key_injective : Function.Injective key := by
  intro e f eq
  cases e; cases f; simp [key] at eq; simp [eq.1,eq.2.1,eq.2.2.1,eq.2.2.2]

def label (v : Values) (e : EntT) (hint : Raw) : Raw :=
  if key (Raw.apply v hint) = key e then hint else .constant e

theorem label_ok (v : Values) (e : EntT) (hint : Raw) :
    Raw.apply v (label v e hint) = e := by
  unfold label
  split
  · exact key_injective (by assumption)
  · rfl

def annotate (v : Values) (es : List EntT) (hints : List Raw) :=
  es.zipWith (label v) hints ++ (es.drop hints.length).map Raw.constant

theorem annotate_ok (v : Values) (es : List EntT) (hints : List Raw) :
    (annotate v es hints).map (Raw.apply v) = es := by
  induction es generalizing hints with
  | nil => simp [annotate]
  | cons e es ih =>
    cases hints with
    | nil =>
      change ((e :: es).map Raw.constant).map (Raw.apply v) = e :: es
      rw [List.map_map]; exact List.map_id ..
    | cons h hs =>
      specialize ih hs
      simp only [annotate,List.zipWith_cons_cons,List.length_cons,List.drop_succ_cons,
        List.cons_append,List.map_cons,label_ok] at ih ⊢
      rw [ih]

def derive (s : Inputs) (small : Bool) (a b : Array Nat) (ly : Lay) : Inputs :=
  let es := distribute (columns ly a b (move small)) (generated (child a b) ly)
  {s with terms := annotate (values a b) es s.terms}

theorem derive_ok (s : Inputs) (small : Bool) (a b : Array Nat) (ly : Lay) :
    RepresentsChild (derive s small a b ly) small a b ly :=
  annotate_ok _ _ _

theorem derive_eq (s : Inputs) (small : Bool) (a b : Array Nat) (ly : Lay)
    (h : RepresentsChild s small a b ly) : derive s small a b ly = s := by
  have same (es : List Raw) : annotate (values a b) (es.map (Raw.apply (values a b))) es = es := by
    induction es with
    | nil => rfl
    | cons x xs ih =>
      have e : label (values a b) (Raw.apply (values a b) x) x = x := by simp [label]
      simp only [annotate,List.map_cons,List.zipWith_cons_cons,List.length_cons,
        List.drop_succ_cons,List.cons_append,e] at ih ⊢
      rw [ih]
  unfold RepresentsChild Represents at h
  simp only [derive,← h,same]

theorem derive_wiring (s : Inputs) (t : Template) (small : Bool) (a b : Array Nat)
    (ly : {l : Lay // l.Ok (child a b)}) (ok : (derive s small a b ly.val).accepts t = true)
    (z : Sparse.Memory) (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    WiringRelE (child a b) ly.val (words (Sparse.lift (inverse (columns ly.val a b (move small)))
      (restored s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) :=
  recover_child (derive s small a b ly.val) t ok small a b ly (derive_ok s small a b ly.val) z sat

-- This check is a reference implementation. A static implementation may
-- use derive_eq to move the comparison outside verification after proving
-- the raw-plan correspondence uniformly in the public words.
abbrev Layout (a b : Array Nat) := {ly : Lay // ly.Ok (child a b)}

def prepare (s : Inputs) (t : Template) (small : Bool) (a b : Array Nat) :
    Option {ly : Layout a b // (derive s small a b ly.val).accepts t = true} := do
  let ly ← solve a b
  if h : (derive s small a b ly.val).accepts t = true then some ⟨ly,h⟩ else none

theorem prepared_wiring (s : Inputs) (t : Template) (small : Bool) (a b : Array Nat)
    (ly : {l : Layout a b // (derive s small a b l.val).accepts t = true})
    (z : Sparse.Memory) (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    WiringRelE (child a b) ly.val.val
      (words (Sparse.lift (inverse (columns ly.val.val a b (move small)))
        (restored s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) :=
  derive_wiring s t small a b ly.val ly.property z sat

end Trial.Entry.DynamicMatrix.Child
