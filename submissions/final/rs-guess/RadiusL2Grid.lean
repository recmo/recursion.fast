import RadiusL2Sheet

namespace RadiusL2.Numeric.Sheet
noncomputable section

inductive Covered (s : Sheet) (p : Bool) (limit : ℤ) : ℕ → ℕ → Prop
  | part {x y : ℕ} (ys : List ℕ) (ok : s.Passed p limit x y ys) : Covered s p limit x y
  | join {x y z : ℕ} (l : Covered s p limit x y) (r : Covered s p limit y z) :
      Covered s p limit x z

def Done (s : Sheet) : Prop :=
  s.valid = true ∧ ∃ a b : ℤ, 0 < 455266*a+134734*b ∧
    s.Covered false a 0 s.h ∧ s.Covered true b s.l D

end
end RadiusL2.Numeric.Sheet
