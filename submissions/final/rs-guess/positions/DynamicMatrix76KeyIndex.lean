import DynamicMatrix76Clocks

namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

namespace Shape
namespace Cached

open Child76.Refine Child76.Refine.PublicSlot
abbrev Table := Std.HashMap Nat PublicSlot.Key
def index (ly : View) (xs : List PublicSlot.Key) : Table :=
  xs.foldr (fun x t => t.insert (ly.wordK (dest x)) x) {}

theorem index_ok (ly : View) (xs : List PublicSlot.Key) (y : Nat) :
    (index ly xs)[y]? = xs.find? (fun x => ly.wordK (dest x) == y) := by
  induction xs with
  | nil => simp [index]
  | cons x xs ih =>
    rw [index,List.foldr_cons,Std.HashMap.getElem?_insert,List.find?_cons]
    rw [index] at ih
    rw [ih]
    cases ly.wordK (dest x) == y <;> rfl

def find (ly : View) := fun y : Nat => (index ly allKeys)[y]?

theorem find_eq (ly : Lay) : find (base ly) = Column.keyAt ly := by
  funext y
  rw [find,index_ok]
  rfl

def slotCheck (ly : View) : Bool :=
  (allKeys.all fun x => (ly.cst? (dest x)).isNone &&
    allKeys.all fun y => decide (ly.wordK (dest x) = ly.wordK (dest y) → x = y)) &&
  [false,true].all fun q => (List.range (2 * PublicSlot.count q)).all fun j =>
    (ly.cst? (PublicSlot.start q+j)).isNone && allKeys.all fun x =>
      decide (ly.wordK (dest x) ≠ ly.wordK (PublicSlot.start q+j))

def updates (ly : View) (f : Nat → Nat) (k : Key) : List (Nat × Coeff) :=
  (List.range (PublicSlot.count k.1)).map fun j =>
    (f (ly.wordK (PublicSlot.start k.1+k.2.2+2*j)),Column.label k.1 k.2.1 j)

def allowed (get : Nat → Option PublicSlot.Key) (f : Nat → Nat) : Mark → Bool
  | .fixed e => (get e.y).isNone ||
      (decide (e.o < 4 ∧ e.x < 1048576) && (e.c == 1 || e.c == ⟨0,1⟩ || e.c == 0))
  | .real _ _ y _ | .imag _ _ y _ => (get y).isNone
  | .route _ _ y _ j => j.choices.all fun d =>
      (get (y+d)).isNone && f (y+d) == f y+d

def substitute (ly : View) (get : Nat → Option PublicSlot.Key) (f : Nat → Nat) : Mark → List Mark
  | .fixed e =>
    match get e.y with
    | none => [.fixed {e with y := f e.y}]
    | some k => (updates ly f k).map (Column.limb e)
  | .real o x y j => [.real o x (f y) j]
  | .imag o x y j => [.imag o x (f y) j]
  | .route o x y c j => [.route o x (f y) c j]

theorem slotCheck_eq (ly : Lay) : slotCheck (base ly) = Child76.Refine.slotCheck ly := rfl
theorem allowed_eq (ly : Lay) (f : Nat → Nat) :
    allowed (find (base ly)) f = Column.supported ly f := by rw [find_eq]; rfl
theorem substitute_eq (ly : Lay) (f : Nat → Nat) :
    substitute (base ly) (find (base ly)) f = Column.substitute ly f := by rw [find_eq]; rfl

end Cached
end Shape
end Trial.Entry.DynamicMatrix.Child
