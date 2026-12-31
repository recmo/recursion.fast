import DynamicMatrix76Static

namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

namespace Gate

def fixed (xs : List Ent) := xs.map (Mark.fixed ∘ dense)

theorem fixed_ok (a b : Array Nat) (xs : List Ent) :
    (fixed xs).map (Mark.eval a b) = xs.map dense := by
  simp [fixed, Function.comp_def, Mark.eval]

def digest (x : Fin 1048576) (one : Nat) (j : Coeff)
    (arg res : List (Nat × FE)) : List Mark :=
  fixed (tagE 2 x arg) ++ [.real 2 x one j] ++ fixed (tagE 3 x res)

def route (x : Fin 1048576) (one y : Nat) (j : Offset)
    (arg res : List (Nat × FE)) : List Mark :=
  fixed (tagE 2 x arg) ++ [.route 2 x y 1 j] ++
    fixed (tagE 2 x [(one,FE.ofK 0)] ++ tagE 3 x res)

def extension (x : Fin 1048576) (one y₀ y₁ : Nat) (j : Coeff)
    (f g res₀ res₁ : List (Nat × FE)) : List Mark :=
  fixed (tagE 2 x f) ++ [.real 2 x y₀ j] ++ fixed (tagE 2 x [(one,FE.ofK 0)] ++ tagE 6 x g) ++
    [.imag 2 x y₁ j] ++ fixed (tagE 6 x [(one,FE.ofK 0)] ++ tagE 3 x res₀ ++ tagE 7 x res₁)

variable (a b : Array Nat) (q : Program) (ly : Lay) (i : Inst) (x : Fin 1048576)

theorem digest_ok (j : Coeff) (op : i.row.op = .lin 0 (j.read a b))
    (slot : ly.slot i.blk i.t i.jf = x.val) :
    (digest x ly.one j (ly.argEnts i 0 1 ++ ly.argEnts i 1 (FE.ofK 0)) (ly.resEnts i)).map
      (Mark.eval a b) = (instEntsX q ly i).map dense := by
  simp only [instEntsX,op,instEnts,slot,digest,List.map_append,fixed_ok]
  simp [tagE,Mark.eval,dense,ofK_mul_xPowT,FE.ofK]

theorem route_ok (j : Offset) (y : Nat) (op : i.row.op = .lin 1 0)
    (slot : ly.slot i.blk i.t i.jf = x.val)
    (target : ly.argEnts i 1 (FE.ofK 1) = [(y + j.read a b, FE.ofK 1)]) :
    (route x ly.one y j (ly.argEnts i 0 1) (ly.resEnts i)).map (Mark.eval a b) =
      (instEntsX q ly i).map dense := by
  simp only [instEntsX,op,instEnts,slot,route,target,List.map_append,fixed_ok]
  simp [tagE,Mark.eval,dense,ofK_mul_xPowT,FE.ofK]
  rfl

theorem extension_ok (j : Coeff) (y₀ y₁ : Nat)
    (op : i.row.op = .e2 (.lin (j.read a b) 0 0) false)
    (slot : ly.slot i.blk i.t i.jf = x.val)
    (re : ly.argEnts i 2 (FE.ofK (j.read a b)) = [(y₀, FE.ofK (j.read a b))])
    (im : ly.argEnts i 3 (FE.ofK (j.read a b)) = [(y₁, FE.ofK (j.read a b))]) :
    (extension x ly.one y₀ y₁ j (ly.argEnts i 0 1) (ly.argEnts i 1 1)
      (ly.resEnts i) (ly.cellEnts .K (i.ck + 1) 1)).map (Mark.eval a b) =
      (instEntsX q ly i).map dense := by
  simp only [instEntsX,op,slot,extension,re,im,List.map_append,fixed_ok]
  simp [tagE,Mark.eval,dense,ofK_mul_xPowT,FE.ofK]

end Gate
end Trial.Entry.DynamicMatrix.Child
