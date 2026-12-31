import DynamicMatrix76Uniform
import DynamicMatrix76Labels

namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

-- Source-side labels use the circuit's digest, query, lane and path
-- indices. Only the encoder knows the serialized coefficient offsets.
inductive Mark where
  | fixed : EntT → Mark
  | route : Fin 4 → Fin 1048576 → Nat → FE2 → Offset → Mark
  | real : Fin 4 → Fin 1048576 → Nat → Coeff → Mark
  | imag : Fin 4 → Fin 1048576 → Nat → Coeff → Mark

def Mark.encode : Mark → Raw
  | .fixed e => .constant e
  | .route o x y c j => .variableWord ⟨⟨o,x,y,c⟩,0,j.index⟩
  | .real o x y j => .variableWord ⟨⟨o,x,y,0⟩,1,j.index⟩
  | .imag o x y j => .variableWord ⟨⟨o,x,y,0⟩,2,j.index⟩

def Mark.eval (a b : Array Nat) : Mark → EntT
  | .fixed e => e
  | .route o x y c j => ⟨o,x,y+j.read a b,c⟩
  | .real o x y j => ⟨o,x,y,⟨j.read a b,0⟩⟩
  | .imag o x y j => ⟨o,x,y,⟨0,j.read a b⟩⟩

theorem Mark.correct (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4) (m : Mark) :
    m.encode.apply (values a b) = m.eval a b := by
  cases m with
  | fixed => rfl
  | route o x y c j =>
    have e : patchWord (values a b) ⟨⟨o,x,y,c⟩,0,j.index⟩ =
        packEntry ⟨o,x,y+j.read a b,c⟩ := by
      simp only [patchWord,packEntry,j.correct a b,Nat.shiftLeft_eq,ite_true]
      congr 1; omega
    rw [encode,Raw.apply,e,roundtrip _ o.isLt x.isLt]
    rfl
  | real o x y j =>
    have e : patchWord (values a b) ⟨⟨o,x,y,0⟩,1,j.index⟩ =
        packEntry ⟨o,x,y,⟨j.read a b,0⟩⟩ := by
      rw [← j.correct a b ha hb]
      rfl
    rw [encode,Raw.apply,e,roundtrip _ o.isLt x.isLt]
    rfl
  | imag o x y j =>
    have e : patchWord (values a b) ⟨⟨o,x,y,0⟩,2,j.index⟩ =
        packEntry ⟨o,x,y,⟨0,j.read a b⟩⟩ := by
      rw [← j.correct a b ha hb]
      rfl
    rw [encode,Raw.apply,e,roundtrip _ o.isLt x.isLt]
    rfl

theorem marks_dense {s : Inputs} {small : Bool} {ly : Lay} {a b : Array Nat}
    (ha : a.size = 7) (hb : b.size = 4) (ms : List Mark)
    (matchRaw : s.terms.Perm (ms.map Mark.encode))
    (matchProgram : Equivalent (ms.map (Mark.eval a b))
      (distribute (columns ly a b (move small)) (denseRows (child a b) ly))) :
    RepresentsDense s small a b ly := by
  have eq := matchRaw.map (Raw.apply (values a b))
  simp only [List.map_map,Function.comp_def,Mark.correct a b ha hb] at eq
  exact (eq.filter (fun e : EntT => e.c != 0)).trans matchProgram

end Trial.Entry.DynamicMatrix.Child
