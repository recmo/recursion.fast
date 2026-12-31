import DynamicMatrix76Substitute
import DynamicMatrix76Alias

namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

open Child76.Refine

-- One chunk of marks per VM instruction. Auxiliary rows are fixed by
-- the layout. Neither a concrete digest nor a raw matrix file is needed.
abbrev Chunks := List (List Mark)

def Source (q : Program) (ly : Lay) (a b : Array Nat) (cs : Chunks) : Prop :=
  List.Forall₂ (fun ms i => ms.map (Mark.eval a b) = (instEntsX q ly i).map dense) cs q.insts

def sourceRows (ly : Lay) (cs : Chunks) := cs.flatten ++ Gate.fixed (auxEnts ly)

theorem Source.rows {q : Program} {ly : Lay} {a b : Array Nat} {cs : Chunks}
    (h : Source q ly a b cs) : (sourceRows ly cs).map (Mark.eval a b) = denseRows q ly := by
  rw [sourceRows,List.map_append,Gate.fixed_ok,denseRows,entsX,List.map_append]
  congr 1
  unfold Source at h
  generalize q.insts = xs at *
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.flatten_cons,List.map_append,List.flatMap_cons,List.map_append,h,ih]

theorem substitute_rows (ly : Lay) (ok : SlotsOk ly) (f : Nat → Nat) (ms : List Mark)
    (supported : ms.all (Column.supported ly f) = true) (a b : Array Nat) :
    (ms.flatMap (Column.substitute ly f)).map (Mark.eval a b) =
      distribute (columns ly a b f) (ms.map (Mark.eval a b)) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.all_cons,Bool.and_eq_true] at supported
    rw [List.flatMap_cons,List.map_append,Column.substitute_ok ok f m supported.1,ih supported.2]
    simp [distribute]

def plan (s : Inputs) (ly : Lay) (small : Bool) (cs : Chunks) : Inputs :=
  {s with terms := (((sourceRows ly cs).flatMap (Column.substitute ly (move small))).map Mark.normalize).map Mark.encode}

def valid (s : Inputs) (t : Template) (ly : Lay) (small : Bool) (cs : Chunks) : Bool :=
  slotCheck ly && (sourceRows ly cs).all (Column.supported ly (move small)) &&
    cached t (plan s ly small cs)

theorem recover_plan (s : Inputs) (t : Template) (small : Bool) (a b : Array Nat)
    (ly : {l : Lay // l.Ok (child a b)}) (cs : Chunks)
    (ok : valid s t ly.val small cs = true)
    (ha : a.size = 7) (hb : b.size = 4) (src : Source (child a b) ly.val a b cs)
    (z : Sparse.Memory) (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    WiringRelE (child a b) ly.val (words (Sparse.lift (inverse (columns ly.val a b (move small)))
      (restored s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) := by
  simp only [valid,Bool.and_eq_true,cached_eq] at ok
  apply recover_dense (plan s ly.val small cs) t ok.2 small a b ly _ z sat
  apply marks_dense ha hb (((sourceRows ly.val cs).flatMap (Column.substitute ly.val (move small))).map Mark.normalize)
  · exact List.Perm.refl _
  · rw [normalize_map,substitute_rows _ (slotCheck_ok _ ok.1.1) _ _ ok.1.2,src.rows]
    exact List.Perm.refl _

end Trial.Entry.DynamicMatrix.Child
