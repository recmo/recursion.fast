import DynamicMatrix76Plan

namespace Trial.Entry.DynamicMatrix.Symbolic
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 8192

-- Bucket once by row. Keep the original entry order within each bucket.
def index {α : Type} (n : Nat) (base : α → EntT) (es : List α) : Array (List α) :=
  es.foldr (fun e a => a.modify (base e).x (e :: ·)) (Array.replicate n [])

theorem lookup {α : Type} (n : Nat) (base : α → EntT) (es : List α)
    (i : Nat) (hi : i < n) :
    (index n base es)[i]? = some (es.filter fun e => (base e).x == i) := by
  induction es with
  | nil => simp [index,hi]
  | cons e es ih =>
    simp only [index,List.foldr_cons,Array.getElem?_modify] at ih ⊢
    by_cases h : (base e).x = i <;> simp [h,ih]

def indexed {α : Type} (n : Nat) (es : List α) (base : α → EntT) (term : α → Term) : Rows :=
  let cache := index n base es
  fun i k => select (cache.getD i []) base term i k

theorem indexed_ok {α : Type} (n : Nat) (es : List α) (base : α → EntT)
    (term : α → Term) (i : Nat) (hi : i < n) (k : Fin 4) :
    indexed n es base term i k = select es base term i k := by
  simp only [indexed,Array.getD_eq_getD_getElem?,lookup _ _ _ i hi]
  simp only [select,List.filter_filter,Option.getD_some]
  apply congrArg (List.map term)
  apply congrArg (fun f => es.filter f)
  funext e
  by_cases h : (base e).x = i <;> simp [h]

def fastPacked (t : Template) : Rows :=
  let cs := indexed 524288 (constantRows t) visible (fixed ∘ visible)
  let ps := indexed 524288 t.patches.toList Patch.base atom
  fun i k => cs i k ++ ps i k

theorem fast_ok (t : Template) (ok : valid t = true)
    (hp : t.patches.toList.all plain = true) (a b : Array Nat) :
    rows (values a b) (bounded 524288 (fastPacked t)) = formRows (sourceRows t a b) := by
  funext i k
  by_cases h : i < 524288
  · rw [← packed_ok t ok hp]
    simp only [rows,bounded,h,ite_true,fastPacked,indexed_ok _ _ _ _ i h,packed]
  · have empty : ((sourceRows t a b).filter fun e =>
        decide (inOE k.val e.o ∧ e.x = i)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      have := below t ok a b e he
      simp only [decide_eq_true_eq]
      omega
    simp only [rows,bounded,ite_eq_right h,formRows,empty,lower,List.map_nil]

def compare (t : Template) (raw : Rows) (release first second : Plan) : Bool :=
  t.patches.toList.all plain &&
  checkFinite 524288 (fastPacked t) raw release first second

theorem compare_ok (t : Template) (ok : valid t = true)
    (raw : Rows) (release first second : Plan)
    (test : compare t raw release first second = true) (a b : Array Nat) :
    let v := values a b
    Sparse.Matches (formRows (sourceRows t a b))
      (Sparse.pass (inv v second) (Sparse.pass (inv v first)
        (Sparse.pass (inv v release) (rows v (bounded 524288 raw))))) := by
  simp only [compare,Bool.and_eq_true] at test
  rw [← fast_ok t ok test.1]
  exact finite_ok _ _ _ _ _ _ _ test.2

open Packed674 Packed674.Columns14.Internal Packed674.Compact.Matrix in
theorem recover_compared (t : Template) (ok : checked t = true)
    (raw : Rows) (release first second : Plan)
    (test : compare t raw release first second = true) (a b : Array Nat) (z : Sparse.Memory)
    (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    let v := values a b
    (∀ i, Sparse.row (rows v (bounded 524288 raw)) i
      (Sparse.lift (inv v release) (Sparse.lift (inv v first)
        (Sparse.lift (inv v second) (z ∘ relocate)))) = 0) ∧
    (∀ r ∈ physical, satisfied z (translate r)) := by
  obtain ⟨good,rev⟩ := checked_ok t ok
  let v := values a b
  exact lift_rows t good rev a b z (inv v release) (inv v first) (inv v second) (rows v (bounded 524288 raw))
    (compare_ok t good raw release first second test a b) sat

end Trial.Entry.DynamicMatrix.Symbolic
