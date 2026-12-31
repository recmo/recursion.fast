import DynamicMatrix76Routes

namespace Trial.Entry.DynamicMatrix.Child.Shape
open Packed674.Unified Packed674.Unified.Terminal Lvm Lvm.Typed Lvm6 Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.QSig Lvm.Bits Lvm.BitsTab
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192

def prodT (z one : C2) : (Nat → C2 → Asm C2) → Nat → List C2 → Asm C2
  | _,0,_ => pure one
  | fac,n+1,y => fac 0 (y.headD z) >>= fun f =>
      prodT z one (fun j => fac (j+1)) n y.tail >>= fun p => lift (g2Mul f p z)

theorem product_ok (s : Pins) (z one : C2) (n : Nat) (y : List C2)
    (fac : Nat → C2 → Asm C2) (g : Nat → C2 → BM C2)
    (ok : ∀ i < n,∀ x,run s (fac i x) = g i x) :
    run s (prodT z one fac n y) = prodFG z one g n y := by
  induction n generalizing y fac g with
  | zero => rfl
  | succ n ih =>
    simp only [prodT,prodFG,run_bind,run_lift]
    refine bindEq (ok _ (by omega) _) fun _ => bindEq ?_ fun _ => rfl
    apply ih
    intro i hi x
    exact ok _ (by omega) _

def restrictT {α : Type} (f : α → Nat → Asm α) : List Nat → α → Asm α
  | [],p => pure p
  | i::is,p => f p i >>= fun q => restrictT f is q

theorem restrict_ok {α : Type} (s : Pins) (f : α → Nat → Asm α)
    (g : α → Nat → BM α) (ps : Array Nat) (m : Nat) (p : α) (h : ps.size = m)
    (ok : ∀ x,∀ i < m,run s (f x i) = g x ps[i]!) :
    run s (restrictT f (List.range m) p) = ps.toList.foldlM g p := by
  have eq : ps.toList = (List.range m).map fun i => ps[i]! := by
    apply List.ext_getElem
    · simp [h]
    intro i hi _
    have hi' : i < ps.size := by simpa using hi
    simp [getElem!_pos ps i hi']
  rw [eq]
  suffices ∀ xs : List Nat,(∀ i ∈ xs,i < m) → ∀ u,
      run s (restrictT f xs u) = (xs.map fun i => ps[i]!).foldlM g u from
    this _ (fun i hi => List.mem_range.mp hi) p
  intro xs
  induction xs with
  | nil => exact fun _ _ => rfl
  | cons i is ih =>
    intro h u
    simp only [restrictT,run_bind,List.map_cons,List.foldlM_cons]
    exact bindEq (ok u i (h i List.mem_cons_self)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

def colsT (z one lam : C2) (y : List C2) (pw acc : C2) : Asm C2 := do
  let r ← restrictT (fun (u,v) i => do
    let w ← lift (g2Mul u lam z)
    let c ← prodT z one (fun j x =>
      linear (.column ⟨i%31,by omega⟩ ⟨j%15,by omega⟩) one x) 15 y
    let t ← lift (g2Mul w c v)
    pure (w,t)) (List.range 31) (pw,acc)
  pure r.2

theorem cols_ok (a b : Array Nat) (z one lam : C2) (y : List C2) (pw acc : C2) :
    run (pins a b) (colsT z one lam y pw acc) =
      publicCols (positions Auth.first a) z one lam y pw acc := by
  simp only [colsT,publicCols,run_bind,run_pure]
  refine bindEq ?_ fun _ => rfl
  apply restrict_ok
  · simp [positions,Auth.first]
  intro x i hi
  rcases x with ⟨u,v⟩
  simp only [run_bind,run_lift,run_pure]
  refine bindEq rfl fun _ => bindEq ?_ fun _ => rfl
  apply product_ok
  intro j hj w
  simp only [run_linear,pins,Coeff.read,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]

end Trial.Entry.DynamicMatrix.Child.Shape
