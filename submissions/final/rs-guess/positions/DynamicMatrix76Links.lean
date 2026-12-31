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

def word (base i l : Nat) : Coeff := .digest ⟨(base+i)%11,by omega⟩ ⟨l%4,by omega⟩

def firstLink (i j l : Nat) : Offset :=
  .first ⟨i%31,by omega⟩ ⟨j%9,by omega⟩ ⟨l%4,by omega⟩

def secondLink (i j l : Nat) : Offset :=
  .second ⟨i%20,by omega⟩ ⟨j%8,by omega⟩ ⟨l%4,by omega⟩

def links (p : List PE6) : Asm Unit := do
  let _ ← lift (directTable p Cost.layout)
  path p Auth.first 7 (word 0) firstLink
  path p Auth.second 4 (word 7) secondLink
  lift (seedChk p Cost.layout)

theorem links_ok (p : List PE6) (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4) :
    run (pins a b) (links p) = publicLinks p Auth.first Auth.second a b := by
  simp only [links,publicLinks,run_bind,run_lift]
  refine bindEq rfl fun _ => bindEq (path_ok _ _ _ _ _ _ _ ha ?_ ?_) fun _ =>
    bindEq (path_ok _ _ _ _ _ _ _ hb ?_ ?_) fun _ => rfl
  · intro i hi l hl
    have h : i < a.size := by omega
    have h' : i < (a++b).size := by simp; omega
    simp only [pins,word,Coeff.read,Nat.zero_add,Nat.mod_eq_of_lt (by omega : i < 11),
      Nat.mod_eq_of_lt hl,getElem!_pos (a++b) i h',Array.getElem_append_left h,getElem!_pos a i h]
  · intro i hi j hj l _
    change i < 31 at hi
    change j ≤ 8 at hj
    simp only [pins,firstLink,Offset.read,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (by omega : j < 9)]
    rfl
  · intro i hi l hl
    have h : i < b.size := by omega
    have h' : 7+i < (a++b).size := by simp; omega
    simp only [pins,word,Coeff.read,Nat.mod_eq_of_lt (by omega : 7+i < 11),
      Nat.mod_eq_of_lt hl,getElem!_pos (a++b) (7+i) h',Array.getElem_append_right (by omega : a.size ≤ 7+i),
      getElem!_pos b i h]
    simp [ha]
  · intro i hi j hj l _
    change i < 20 at hi
    change j ≤ 7 at hj
    simp only [pins,secondLink,Offset.read,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (by omega : j < 8)]
    rfl

end Trial.Entry.DynamicMatrix.Child.Shape
