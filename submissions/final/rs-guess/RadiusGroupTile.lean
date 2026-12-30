import RadiusGroupBounds
import RadiusGroupCheck

namespace RadiusCollect
open RadiusHistory RadiusHistory.Band RadiusAlign
noncomputable section

structure Tile where
  plan : Plan
  dual : List ℕ
  eta : ℕ
  cs : List Cut
  k : ℕ
  m : ℕ
  n : ℕ
  c : ℕ
  step : ℕ
  lo : ℕ
  hi : ℕ

namespace Tile
variable (t : Tile)

def form := Formula.compile t.plan t.eta t.dual

def vec (x : ℕ × ℕ) :=
  vector t.k t.m t.n x.1 x.2 t.c t.step t.lo t.hi t.cs
    (Scalar.cuts x.1 x.2 x.1) (Scalar.cuts x.1 x.2 x.2)

def left (x : ℕ × ℕ) : Point := ⟨leftInt (t.vec x),Scalar.table x.1 x.2 x.1⟩
def right (x : ℕ × ℕ) : Point := ⟨rightInt (t.vec x),Scalar.table x.1 x.2 x.2⟩

def row (x : ℕ × ℕ) :=
  decide (x.1 < x.2) && decide (x.2 ≤ TiltFloor.Y) &&
    (merge t.plan.rows).all (fun u => Scalar.validRange u.key)

def safe (d : t.form.Inputs → ℕ) (x : ℕ × ℕ) :=
  Formula.vectorOK (t.vec x) && t.form.valuesOK d (t.left x) &&
    t.form.valuesOK d (t.right x)

def test (x : ℕ × ℕ) := Scalar.passed t.plan t.dual t.eta t.cs
  t.k t.m t.n x.1 x.2 t.c t.step t.lo t.hi

variable (d : t.form.Inputs → ℕ) (xs : ℕ → ℕ × ℕ)

def point (i : ℕ) := if i%2 = 0 then t.left (xs (i/2)) else t.right (xs (i/2))

def valid := (List.range 8).all fun j => t.safe d (xs j)

theorem values (ok : t.valid d xs = true) (i : ℕ) (mem : i ∈ lanes) :
    t.form.Values d (t.point xs i) := by
  have lt : i < 16 := Finset.mem_range.mp mem
  have good := List.all_eq_true.mp ok (i/2) (List.mem_range.mpr (by omega))
  simp only [safe,Bool.and_eq_true] at good
  unfold point
  split
  · exact t.form.values_sound d _ good.1.2 (fun j => (Formula.vector_sound _ good.1.1 j).1)
  · exact t.form.values_sound d _ good.2 (fun j => (Formula.vector_sound _ good.1.1 j).2)

def signs := (t.form.encode d (t.point xs) lanes).check

theorem test_of_packet (correct : ∀ x ∈ merge t.plan.rows, Signs x)
    (bound : t.form.limitsOK d = true) (ok : t.valid d xs = true)
    (pass : t.signs d xs = true) (j : ℕ) (lt : j < 8) (rowOK : t.row (xs j) = true) :
    t.test (xs j) = true := by
  have valid := t.values d xs ok
  have positive (i : ℕ) (hi : i < 16) :
      0 < t.plan.sign t.eta t.dual (t.point xs i).input (t.point xs i).table := by
    have mem : i ∈ lanes := Finset.mem_range.mpr hi
    exact Formula.plan_positive _ _ _ correct (t.form.encode d (t.point xs) lanes)
      (Formula.fits (t.form.limits_sound d bound) valid (by exact fun _ h => h))
      pass i mem _ (Formula.encodes i (valid i mem))
  have a := positive (2*j) (by omega)
  have b := positive (2*j+1) (by omega)
  rw [show t.point xs (2*j) = t.left (xs j) by
    unfold point; rw [ite_eq_left (by omega),show 2*j/2 = j by omega]] at a
  rw [show t.point xs (2*j+1) = t.right (xs j) by
    unfold point; rw [ite_eq_right (by omega),show (2*j+1)/2 = j by omega]] at b
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rowOK,decide_eq_true a⟩,
    decide_eq_true b⟩

def fill (cells : List (ℕ × ℕ)) (i : ℕ) :=
  cells[i]?.getD (cells.headD (0,1))

theorem test_batch (correct : ∀ x ∈ merge t.plan.rows, Signs x)
    (bound : t.form.limitsOK d = true) (cells : List (ℕ × ℕ))
    (ok : t.valid d (fill cells) = true) (pass : t.signs d (fill cells) = true)
    (rows : (cells.take 8).all t.row = true) :
    (cells.take 8).all t.test = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨j,hj,h⟩ := List.getElem_of_mem hx
  have lt : j < 8 := hj.trans_le (List.length_take_le ..)
  have e : fill cells j = x := by
    simp only [List.length_take] at hj
    rw [fill,← h,List.getElem_take,List.getElem?_eq_getElem (by omega)]
    rfl
  have r := List.all_eq_true.mp rows x hx
  rw [← e] at r ⊢
  exact t.test_of_packet d _ correct bound ok pass j lt r
end Tile
end
end RadiusCollect
#print axioms RadiusCollect.Tile.test_batch
