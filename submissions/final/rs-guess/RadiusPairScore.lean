import RadiusPairOffers

namespace RadiusHistory.AuxDebit.PairCheck
open RadiusChord
noncomputable section

def base (support cash debt y : ℕ) (x : ℝ) :=
  (support:ℝ) + ((cash:ℝ)-debt)*(M:ℝ)^3*x + y*(M:ℝ)^4*x^2

theorem base_lower (C : Cell) (l h : ℕ)
    (hl : C.l = coord l) (hh : C.h = coord h) (lh : l ≤ h)
    (support cash debt y : ℕ) :
    Lower C (base support cash debt y)
      ((support:ℝ)+((cash:ℝ)+y*l)*l*(M:ℝ)^2-debt*l*(M:ℝ)^2)
      ((support:ℝ)+((cash:ℝ)+y*h)*h*(M:ℝ)^2-debt*h*(M:ℝ)^2)
      ((y:ℝ)*↑(h-l:ℕ)*↑(h-l:ℕ)*(M:ℝ)^2) := by
  have el : (l:ℝ) = M*C.l := by rw [hl,coord,mul_div_cancel₀ _ pos.ne']
  have eh : (h:ℝ) = M*C.h := by rw [hh,coord,mul_div_cancel₀ _ pos.ne']
  constructor
  · rw [el,base]; exact le_of_eq (by ring)
  · rw [eh,base]; exact le_of_eq (by ring)
  · rw [Nat.cast_sub lh,el,eh]
    unfold base Cell.err Cell.y Cell.u mix
    exact le_of_eq (by ring)

def credit (support cash y wc mc z : ℕ) (x : Point) (v : ℕ) :=
  support+(cash+y*z)*z*M^2+wc*z*(M^3-x.highDef)+(v+mc*x.marks)*M

def debit (debt wb mb z : ℕ) (x : Point) :=
  debt*z*M^2+wb*z*(M^3-x.lowDef)+mb*x.upperMarks*M

def test (l h : ℕ) (a b : Column) (v : Totals) (support cash debt y wc wb mc mb : ℕ) :=
  let d := h-l
  let pos := y*d*d*M^2+(v.pos+mc*a.mp+mb*b.mp)*M+
    wc*(h*(a.hp-a.hn)+d*a.l.highDef)+wb*(h*(b.hp-b.hn)+d*b.h.highDef)
  let neg := (v.neg+mc*a.mn+mb*b.mn)*M+
    wc*(l*(a.hn-a.hp)+d*a.h.lowDef)+wb*(l*(b.hn-b.hp)+d*b.l.lowDef)
  margins (credit support cash y wc mc l a.l v.l-debit debt wb mb l b.l)
    (credit support cash y wc mc h a.h v.h-debit debt wb mb h b.h) (pos-neg)

def score (support cash debt y wc wb mc mb : ℕ) (F H B D E : ℝ → ℝ) (x : ℝ) :=
  base support cash debt y x + M*(F x + mc*D x + mb*E x) + wc*H x + wb*B x

theorem score_positive (C : Cell) (l h : ℕ) (a b : Column) (v : Totals)
    (support cash debt y wc wb mc mb : ℕ) (F H B D E : ℝ → ℝ)
    (hl : C.l = coord l) (hh : C.h = coord h) (lh : l ≤ h)
    (f : Lower C F v.l v.h ((v.pos:ℝ)-v.neg))
    (early : Lower C H ↑(l*(M^3-a.l.highDef):ℕ) ↑(h*(M^3-a.h.highDef):ℕ)
      ((↑(h*(a.hp-a.hn)+(h-l)*a.l.highDef:ℕ):ℝ)-↑(l*(a.hn-a.hp)+(h-l)*a.h.lowDef:ℕ)))
    (late : Lower C B (-↑(l*(M^3-b.l.lowDef):ℕ)) (-↑(h*(M^3-b.h.lowDef):ℕ))
      ((↑(h*(b.hp-b.hn)+(h-l)*b.h.highDef:ℕ):ℝ)-↑(l*(b.hn-b.hp)+(h-l)*b.l.lowDef:ℕ)))
    (ma : Lower C D a.l.marks a.h.marks ((a.mp:ℝ)-a.mn))
    (ma' : Lower C E (-(b.l.upperMarks:ℝ)) (-(b.h.upperMarks:ℝ)) ((b.mp:ℝ)-b.mn))
    (ok : test l h a b v support cash debt y wc wb mc mb = true) :
    0 < score support cash debt y wc wb mc mb F H B D E C.y := by
  have root := base_lower C l h hl hh lh support cash debt y
  have sums := ((f.add (ma.mul mc)).add (ma'.mul mb)).mul M
  have bound := ((root.add sums).add (early.mul wc)).add (late.mul wb)
  unfold test at ok
  apply Lower.positive (C := C) (F := score support cash debt y wc wb mc mb F H B D E) _ ok
  unfold score
  convert bound using 1 <;> simp only [credit,debit,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] <;> ring

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.score_positive
