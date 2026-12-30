import RadiusGroupAll

namespace RadiusCollect
open RadiusCover

abbrev Cells := List (ℕ × ℕ)

def assignments (i : ℕ) : Tree → ℕ → ℕ → Cells
  | .stop m,l,h => if m.testBit i then [(l,h)] else []
  | .fork m a b,l,h =>
    (if m.testBit i then [(l,h)] else []) ++
    assignments i a l ((l+h)/2) ++ assignments i b ((l+h)/2) h

theorem assigned (P : ℕ → ℕ → Bool) (i : ℕ) (t : Tree) (l h : ℕ) :
    (assignments i t l h).all (Function.uncurry P) = Plain.inspect P i t l h := by
  induction t generalizing l h with
  | stop m => cases e : m.testBit i <;> simp [assignments,Plain.inspect,e]
  | fork m a b ha hb =>
    cases e : m.testBit i <;> simp [assignments,Plain.inspect,e,ha,hb,Bool.and_assoc]

theorem batch (P : ℕ → ℕ → Bool) (xs : Cells) (n : ℕ)
    (front : (xs.take n).all (Function.uncurry P) = true)
    (back : (xs.drop n).all (Function.uncurry P) = true) :
    xs.all (Function.uncurry P) = true := by
  simpa only [List.take_append_drop] using
    (show (xs.take n ++ xs.drop n).all (Function.uncurry P) = true by
      rw [List.all_append,front,back]; rfl)

end RadiusCollect
