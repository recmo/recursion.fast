import ParentCoefficient

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Finset
open Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

def contributions (r : Packed674.Compact.Result) (k i b : Nat) :=
  r.state.weights ⟨k%32,by omega⟩ * invFrobFE2 k (eqAtFB r.sp.1.point 2501) *
    laneCoeff r.sp.1 i b k

def update (r : Packed674.Compact.Result) (k i : Nat) (w : Array FE2) (b : Nat) :=
  w.set! (2*i+b) (w[2*i+b]! + contributions r k i b)

def lanes (r : Packed674.Compact.Result) (k : Nat) (w : Array FE2) (i : Nat) :=
  (List.range 2).foldl (update r k i) w

def conjugate (r : Packed674.Compact.Result) (w : Array FE2) (k : Nat) :=
  (List.range 8).foldl (lanes r k) w

def coefficients (r : Packed674.Compact.Result) :=
  (List.range 32).foldl (conjugate r) (Array.replicate 16 (0:FE2))

def parentAddr (j : Nat) := 2*cell (j/2%4) (2499+j/8)+j%2

theorem loop_eq (r : Packed674.Compact.Result) :
    Packed674.Columns14.Internal.parentTerms r =
      Array.ofFn (fun j : Fin 16 => (parentAddr j.val,(coefficients r)[j.val]!)) := by
  simp only [Packed674.Columns14.Internal.parentTerms,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,coefficients,
    parentAddr,List.range_eq_range']
  rfl

theorem fold_read (f : Array FE2 → Nat → Array FE2) (n j : Nat) (_hj : j < 16)
    (v : Nat → FE2)
    (step : ∀ i < n, ∀ w : Array FE2, w.size = 16 →
      (f w i).size = 16 ∧ (f w i)[j]! = w[j]! + v i)
    (w : Array FE2) (hw : w.size = 16) :
    ((List.range n).foldl f w).size = 16 ∧
    ((List.range n).foldl f w)[j]! = w[j]! + ∑ i ∈ range n, v i := by
  induction n with
  | zero => simp [hw]
  | succ n ih =>
    obtain ⟨sz,atj⟩ := ih (fun i hi => step i (by omega))
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,sum_range_succ]
    obtain ⟨a,b⟩ := step n (by omega) _ sz
    exact ⟨a,by rw [b,atj,add_assoc]⟩

theorem lanes_read (r : Packed674.Compact.Result) (k i u a : Nat) (hu : u < 8) (ha : a < 2)
    (w : Array FE2) (hw : w.size = 16) :
    (lanes r k w i).size = 16 ∧ (lanes r k w i)[2*u+a]! =
      w[2*u+a]! + if i = u then contributions r k u a else 0 := by
  let v := fun b => if i = u ∧ b = a then contributions r k i b else 0
  have h : (∑ b ∈ range 2, v b) = if i = u then contributions r k u a else 0 := by
    by_cases hi : i = u
    · simp [v,hi,ha]
    · simp [v,hi]
  rw [← h]
  apply fold_read _ _ _ (by omega) v _ w hw
  intro b hb t ht
  simp only [update,Array.set!_eq_setIfInBounds,Array.size_setIfInBounds,ht,true_and]
  have lt : 2*u+a < t.size := by omega
  rw [getElem!_pos _ _ (by rw [Array.size_setIfInBounds]; exact lt),
    Array.getElem_setIfInBounds lt]
  by_cases eq : 2*i+b = 2*u+a
  · obtain ⟨rfl,rfl⟩ : i = u ∧ b = a := by omega
    simp [v,getElem!_pos t (2*i+b) lt]
  · have ne : ¬ (i = u ∧ b = a) := by omega
    simp [eq,v,ne,getElem!_pos t (2*u+a) lt]

theorem conjugate_read (r : Packed674.Compact.Result) (k u a : Nat) (hu : u < 8) (ha : a < 2)
    (w : Array FE2) (hw : w.size = 16) :
    (conjugate r w k).size = 16 ∧ (conjugate r w k)[2*u+a]! =
      w[2*u+a]! + contributions r k u a := by
  have h := fold_read (lanes r k) 8 (2*u+a) (by omega)
    (fun i => if i = u then contributions r k u a else 0)
    (fun i _ => lanes_read r k i u a hu ha) w hw
  simpa only [conjugate,sum_ite_eq',mem_range,ite_eq_left hu] using h

theorem coefficients_read (r : Packed674.Compact.Result) (u a : Nat) (hu : u < 8) (ha : a < 2) :
    (coefficients r)[2*u+a]! = ∑ k ∈ range 32, contributions r k u a := by
  have h := fold_read (conjugate r) 32 (2*u+a) (by omega) (fun k => contributions r k u a)
    (fun k _ => conjugate_read r k u a hu ha) (Array.replicate 16 (0:FE2)) (by simp)
  have lt : 2*u+a < (Array.replicate 16 (0:FE2)).size := by rw [Array.size_replicate]; omega
  rw [coefficients,h.2,getElem!_pos _ (2*u+a) lt,Array.getElem_replicate,zero_add]

end Packed674.Shared.PrivateGrid
