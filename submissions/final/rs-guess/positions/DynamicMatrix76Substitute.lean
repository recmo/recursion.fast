import DynamicMatrix76Columns
import DynamicMatrix76Offsets

namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192

open Child76.Refine Child76.Refine.PublicSlot

namespace Column

def supported (ly : Lay) (f : Nat → Nat) : Mark → Bool
  | .fixed e => (keyAt ly e.y).isNone ||
      (decide (e.o < 4 ∧ e.x < 1048576) && (e.c == 1 || e.c == ⟨0,1⟩ || e.c == 0))
  | .real _ _ y _ | .imag _ _ y _ => (keyAt ly y).isNone
  | .route _ _ y _ j => j.choices.all fun d =>
      (keyAt ly (y+d)).isNone && f (y+d) == f y+d

def limb (e : EntT) (p : Nat × Coeff) : Mark :=
  let o : Fin 4 := ⟨e.o%4,by omega⟩
  let x : Fin 1048576 := ⟨e.x%1048576,by omega⟩
  if e.c = 1 then .real o x p.1 p.2
  else if e.c = 0 then .fixed {e with y := p.1}
  else .imag o x p.1 p.2

def substitute (ly : Lay) (f : Nat → Nat) : Mark → List Mark
  | .fixed e =>
    match keyAt ly e.y with
    | none => [.fixed {e with y := f e.y}]
    | some k => (updates ly f k).map (limb e)
  | .real o x y j => [.real o x (f y) j]
  | .imag o x y j => [.imag o x (f y) j]
  | .route o x y c j => [.route o x (f y) c j]

theorem limb_ok (e : EntT) (p : Nat × Coeff) (a b : Array Nat)
    (bounds : e.o < 4 ∧ e.x < 1048576) (c : e.c = 1 ∨ e.c = ⟨0,1⟩ ∨ e.c = 0) :
    (limb e p).eval a b = {e with y := p.1,c := Symbolic.scale e.c (p.2.read a b)} := by
  rcases c with h|h|h
  · simp [limb,h,Mark.eval,Symbolic.scale_eq,Nat.mod_eq_of_lt bounds.1,Nat.mod_eq_of_lt bounds.2]
    rfl
  · have ne1 : (⟨0,1⟩ : FE2) ≠ 1 := by decide
    have ne0 : (⟨0,1⟩ : FE2) ≠ 0 := by decide
    rw [Symbolic.scale_eq,h,mul_comm,show (⟨0,1⟩ : FE2) = xPowT 1 from rfl,ofK_mul_xPowT]
    simp [limb,h,Mark.eval,Nat.mod_eq_of_lt bounds.1,Nat.mod_eq_of_lt bounds.2,ne1,ne0]
  · simp [limb,h,Mark.eval,Symbolic.scale_eq]

theorem substitute_ok {ly : Lay} (ok : SlotsOk ly) (f : Nat → Nat) (m : Mark)
    (good : supported ly f m = true) (a b : Array Nat) :
    ((substitute ly f m).map (Mark.eval a b)) =
      distribute (columns ly a b f) [m.eval a b] := by
  cases m with
  | fixed e =>
    cases hk : keyAt ly e.y with
    | none =>
      simp [substitute,hk,distribute,Mark.eval,absent _ _ hk,Symbolic.scale]
    | some k =>
      simp [supported,hk] at good
      simp only [substitute,hk,List.map_map,distribute,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,Mark.eval,present ok _ _ hk,Function.comp_def]
      apply List.map_congr_left
      intro p _
      exact limb_ok e p a b good.1 (by tauto)
  | real o x y j =>
    simp [supported] at good
    simp [substitute,distribute,Mark.eval,absent _ _ good,Symbolic.scale]
  | imag o x y j =>
    simp [supported] at good
    simp [substitute,distribute,Mark.eval,absent _ _ good,Symbolic.scale]
  | route o x y c j =>
    simp [supported] at good
    obtain ⟨hy,hf⟩ := good _ (j.choice a b)
    simp [substitute,distribute,Mark.eval,absent _ _ hy,hf,Symbolic.scale]

end Column
end Trial.Entry.DynamicMatrix.Child
