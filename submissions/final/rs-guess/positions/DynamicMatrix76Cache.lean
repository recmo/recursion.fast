import DynamicMatrix76Input
namespace Trial.Entry.DynamicMatrix.Symbolic
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 8192


-- Materialize all three lookup tables before the selector loop. Without
-- this boundary an eta-expanded Rows may recompute index on each lookup.
structure Cache where
  fixedTerms : Array (List EntT)
  edits : Array (List Patch)
  rawTerms : Array (List Raw)

-- Insert a pattern directly into the row index. Folding from the right
-- preserves the list order without flattening the full expanded matrix.
def constantIndex (t : Template) :=
  t.groups.foldr (fun h a =>
    (t.patterns.getD h.pat #[]).foldr (fun tap (b : Array (List EntT)) =>
      let e := combine h tap
      b.modify (visible e).x (e :: ·)) a)
    (Array.replicate 524288 [])

theorem constantIndex_eq (t : Template) :
    constantIndex t = index 524288 visible (constantRows t) := by
  simp only [constantIndex,index,constantRows,← Array.foldr_toList,
    List.foldr_flatMap,List.foldr_map]

def cache (t : Template) (s : Inputs) : Cache :=
  ⟨constantIndex t,
   index 524288 Patch.base t.patches.toList,
   index 524288 Raw.base s.terms⟩

-- Select and lower in one pass so matched entries need no temporary list.
@[inline] def picked {α : Type} (es : List α) (base : α → EntT)
    (term : α → Term) (i : Nat) (k : Fin 4) :=
  es.filterMap fun e =>
    if inOE k.val (base e).o ∧ (base e).x = i then some (term e) else none

theorem picked_eq {α : Type} (es : List α) (base : α → EntT)
    (term : α → Term) (i : Nat) (k : Fin 4) :
    picked es base term i k = select es base term i k := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : inOE k.val (base e).o ∧ (base e).x = i
    · simp [picked,select,h.1,h.2] at ih ⊢
      exact ih
    · simp only [picked,select,List.filterMap_cons,List.filter_cons,
        ite_eq_right h,decide_eq_true_eq] at ih ⊢
      exact ih

def Cache.publicRows (c : Cache) : Rows := fun i k =>
  picked (c.fixedTerms.getD i []) visible (fixed ∘ visible) i k ++
  picked (c.edits.getD i []) Patch.base atom i k

def Cache.source (c : Cache) : Rows := fun i k =>
  picked (c.rawTerms.getD i []) Raw.base Raw.symbol i k

@[noinline] def Cache.run (c : Cache) (s : Inputs) : Bool :=
  checkFinite 524288 c.publicRows c.source s.release s.first s.second

def cached (t : Template) (s : Inputs) : Bool :=
  checked t && s.terms.all Raw.good &&
    (t.patches.toList.all plain && (cache t s).run s)

theorem cached_eq (t : Template) (s : Inputs) : cached t s = s.accepts t := by
  unfold cached Cache.run Cache.publicRows Cache.source
  simp only [picked_eq,cache,constantIndex_eq]
  rfl

end Trial.Entry.DynamicMatrix.Symbolic
