import RadiusPairColumn

namespace RadiusHistory.AuxDebit.PairCheck
noncomputable section

variable (C : Cell) (l h : ℕ)

theorem signed {p q : ℕ} {x : ℝ} (low : (l:ℝ) ≤ x) (high : x ≤ h) :
    x*((p:ℝ)-q) ≤ (h:ℝ)*↑(p-q:ℕ) - (l:ℝ)*↑(q-p:ℕ) := by
  have eq : (p:ℝ)-q = ↑(p-q:ℕ) - (↑(q-p:ℕ):ℝ) := by
    rw [sub_eq_sub_iff_add_eq_add,← Nat.cast_add,← Nat.cast_add]
    exact_mod_cast (show p+(q-p) = (p-q)+q by omega)
  rw [eq,mul_sub]
  exact sub_le_sub (mul_le_mul_of_nonneg_right high (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg _))

theorem product (hl : C.l = coord l) (hh : C.h = coord h) (lh : l ≤ h)
    {p q a b : ℕ} {e s t w : ℝ}
    (error : e = C.y*s + C.u*C.delta*t)
    (bound : s ≤ C.u*w) (price : (M:ℝ)^3*w ≤ (p:ℝ)-q)
    (gap : (M:ℝ)^3*t ≤ (a:ℝ)-b) :
    (M:ℝ)^4*e ≤ C.u*(↑(h*(p-q)+(h-l)*a:ℕ)-(↑(l*(q-p)+(h-l)*b:ℕ):ℝ)) := by
  have pm := pos
  have el : (l:ℝ) = M*C.l := by rw [hl,coord,mul_div_cancel₀ _ pm.ne']
  have eh : (h:ℝ) = M*C.h := by rw [hh,coord,mul_div_cancel₀ _ pm.ne']
  have L := mul_le_mul_of_nonneg_left C.inside.1 pm.le
  have H := mul_le_mul_of_nonneg_left C.inside.2 pm.le
  rw [← el] at L
  rw [← eh] at H
  have Y := (Nat.cast_nonneg l).trans L
  have gap' := mul_le_mul_of_nonneg_left gap (sub_nonneg.mpr (L.trans H))
  have step := (mul_le_mul_of_nonneg_left price Y).trans (signed l h L H)
  have aux := mul_le_mul_of_nonneg_left (add_le_add step gap') C.weight.1
  have direct := mul_le_mul_of_nonneg_left bound
    (mul_nonneg (show 0 ≤ (M:ℝ)^4 by positivity) (C.left.trans C.inside.1))
  rw [error,Cell.delta]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub lh,el,eh] at aux ⊢
  linarith only [aux,direct]

theorem weighted (hl : C.l = coord l) (hh : C.h = coord h)
    (lh : l ≤ h) (hm : h ≤ M) (n : ℕ) :
    let a := column l h (n+2) false
    let b := column l h (n+2) true
    let e := (M:ℝ)^4*C.err (Cell.scaled (hit (n+1)))
    e ≤ C.u*(↑(h*(a.hp-a.hn)+(h-l)*a.l.highDef:ℕ)-
      (↑(l*(a.hn-a.hp)+(h-l)*a.h.lowDef:ℕ):ℝ)) ∧
    -e ≤ C.u*(↑(h*(b.hp-b.hn)+(h-l)*b.h.highDef:ℕ)-
      (↑(l*(b.hn-b.hp)+(h-l)*b.l.lowDef:ℕ):ℝ)) := by
  have co := columns C n l h hl hh lh hm
  have L := enclose n l (lh.trans hm)
  have H := enclose n h hm
  have e := C.product_error (hit (n+1))
  constructor
  · apply product C l h hl hh lh e (C.hit_error _).1 co.1
    rw [hl,hh]
    change _ ≤ ((point (n+2) l).highDef:ℝ)-(point (n+2) h).lowDef
    linarith only [L.highDef,H.lowDef]
  · rw [← mul_neg]
    have neg := congrArg Neg.neg e
    rw [neg_add,← mul_neg,← mul_neg,neg_sub] at neg
    apply product C l h hl hh lh neg (C.hit_error _).2 co.2.1
    rw [hl,hh]
    change _ ≤ ((point (n+2) h).highDef:ℝ)-(point (n+2) l).lowDef
    linarith only [H.highDef,L.lowDef]

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.weighted
