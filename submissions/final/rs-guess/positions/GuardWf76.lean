import DynamicMatrix76Compile
import Child76Guard
namespace Trial.Entry.DynamicMatrix.Child.Shape
open RecursionFast LeanVM.Parameters Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build
open Lvm6 Lvm6.Gsp Lvm6.Ty Lvm6.Node.Dep
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

def rowCheck (k e : Nat) (dims : List Nat) (tK tE : Nat) (r : Tag) :=
  match r with
  | .route a y j => j.choices.all fun v =>
      rowOkH k e dims tK tE ⟨.lin 1 0,.K,[a,(kc (y+v)).addr]⟩
  | _ => rowOkH k e dims tK tE (read blank r)

variable (a b : Array Nat)

theorem rowCheck_ok (k e : Nat) (dims : List Nat) (tK tE : Nat) (r : Tag)
    (ok : rowCheck k e dims tK tE r = true) :
    rowOkH k e dims tK tE (read (pins a b) r) = true := by
  cases r with
  | route x y j => exact List.all_eq_true.mp ok _ (Offset.choice a b j)
  | fixed _ => exact ok
  | digest _ _ => exact ok
  | linear _ _ _ => exact ok

def tplCheck (dims : List Nat) (tK tE : Nat) : Nat → Nat → List Tag → Bool
  | _,_,[] => true
  | k,e,r::rs => rowCheck k e dims tK tE r &&
    tplCheck dims tK tE (k+wF .K (read blank r)) (e+wF .E (read blank r)) rs

theorem tplCheck_ok (dims : List Nat) (tK tE k e : Nat) (xs : List Tag)
    (ok : tplCheck dims tK tE k e xs = true) :
    tplOkLH dims tK tE k e (xs.map (read (pins a b))) = true := by
  induction xs generalizing k e with
  | nil => rfl
  | cons r rs ih =>
    simp only [tplCheck,Bool.and_eq_true,wF_eq] at ok
    simp only [List.map_cons,tplOkLH,Bool.and_eq_true,wF_eq,weight (pins a b)]
    exact ⟨rowCheck_ok a b _ _ _ _ _ _ ok.1, ih _ _ ok.2⟩

def wellFormed : Ptr → List Batch → Bool
  | _, [] => true
  | p,u::us =>
    let q := block blank u
    let c := cntF q
    tplCheck u.1 c.1 c.2.1 p.k p.e u.2 &&
      wellFormed ⟨p.k+c.1*q.size,p.e+c.2.1*q.size⟩ us

theorem wellFormed_ok (p : Ptr) (bs : List Batch) (ok : wellFormed p bs = true) :
    blocksOkLH p (bs.map (block (pins a b))) = true := by
  induction bs generalizing p with
  | nil => rfl
  | cons u us ih =>
    have size : (block (pins a b) u).size = (block blank u).size := rfl
    simp only [wellFormed,cntF_eq,Bool.and_eq_true] at ok
    simp only [List.map_cons,blocksOkLH,cntF_eq,tw (pins a b),size,Bool.and_eq_true]
    exact ⟨tplCheck_ok a b _ _ _ _ _ _ ok.1,ih _ ok.2⟩

end Trial.Entry.DynamicMatrix.Child.Shape
