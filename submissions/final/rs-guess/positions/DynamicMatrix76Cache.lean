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

def cache (t : Template) (s : Inputs) : Cache :=
  ⟨index 524288 visible (constantRows t),
   index 524288 Patch.base t.patches.toList,
   index 524288 Raw.base s.terms⟩

def Cache.publicRows (c : Cache) : Rows := fun i k =>
  select (c.fixedTerms.getD i []) visible (fixed ∘ visible) i k ++
  select (c.edits.getD i []) Patch.base atom i k

def Cache.source (c : Cache) : Rows := fun i k =>
  select (c.rawTerms.getD i []) Raw.base Raw.symbol i k

@[noinline] def Cache.run (c : Cache) (s : Inputs) : Bool :=
  checkFinite 524288 c.publicRows c.source s.release s.first s.second

def cached (t : Template) (s : Inputs) : Bool :=
  checked t && s.terms.all Raw.good &&
    (t.patches.toList.all plain && (cache t s).run s)

theorem cached_eq (t : Template) (s : Inputs) : cached t s = s.accepts t := rfl

end Trial.Entry.DynamicMatrix.Symbolic
