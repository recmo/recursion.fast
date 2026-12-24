import PackedFoldRow

namespace Packed674.BEEP
open Lvm LeanVM.Parameters
set_option maxHeartbeats 350000
set_option maxRecDepth 5000

variable {α : Type} [Inhabited α]

def zipStep (act : FE2 → α → FE2) (x : FE2) (st : FE2 × Subarray α) : Id (ForInStep (FE2 × Subarray α)) :=
  match Std.Stream.next? st.2 with
  | none => pure (.done st)
  | some (c,s') => pure (.yield (st.1 + act x c,s'))

def stream (poly : Array α) (i : Nat) (h : i ≤ poly.size) : Subarray α :=
  ⟨{ array := poly, start := i, stop := poly.size, start_le_stop := h, stop_le_array_size := le_rfl }⟩

theorem stream_step (act : FE2 → α → FE2) (poly : Array α) (i : Nat) (h : i < poly.size) (x acc : FE2) :
    zipStep act x (acc,stream poly i h.le) =
      pure (ForInStep.yield (acc+act x poly[i]!,stream poly (i+1) h)) := by
  rw [getElem!_pos poly i h]
  have eq : Std.Stream.next? (stream poly i h.le) = some (poly[i],stream poly (i+1) h) := by
    change (if hj : i < poly.size then some (poly[i],stream poly (i+1) hj) else none) = _
    rw [dite_eq_left h]
  simp only [zipStep,eq]

theorem zip_sum (act : FE2 → α → FE2) (val : α → E2)
    (ha : ∀ x y, (act x y).toE2 = x.toE2 * val y) (xs : List FE2) (poly : Array α) (i : Nat) (h : i+xs.length ≤ poly.size)
    (acc : FE2) :
    (Id.run (forIn xs (acc,stream poly i (by omega)) (zipStep act))).1.toE2 =
      acc.toE2 + ∑ j ∈ Finset.range xs.length, xs[j]!.toE2 * val poly[i+j]! := by
  induction xs generalizing i acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons,stream_step act poly i (by simp at h; omega)]
    simp only [pure_bind,List.length_cons,Finset.sum_range_succ']
    rw [ih (i+1) (by simp at h; omega)]
    simp only [FE2.toE2_add,ha,List.getElem!_cons_succ,List.getElem!_cons_zero,
      Nat.add_zero,show ∀ j, i+1+j = i+(j+1) from fun _ => by omega]
    ring

end Packed674.BEEP
