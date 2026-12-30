import RadiusGroupEvaluator

namespace RadiusCollect.Scalar
open RadiusHistory.TiltFloor RangeData
noncomputable section

theorem ceil_le (x : ℕ) {d : ℕ} (p : 0 < d) : x ≤ d*divideUp x d := by
  have t : x+d-1 < divideUp x d*d+d := Nat.lt_div_mul_add p
  rw [Nat.mul_comm]
  omega

theorem gap_ok (l h f b : ℕ) :
    let a := gap l h f b
    gapOK l h b a.base (upperMiss l (f-2)) (upperMiss l (f-3)) a.two a.three := by
  let g := divideUp ((h-l)^2*b*(b-1)) (8*10^9)
  let c := divideUp ((h-l)^2*decimalScale) (4*l^2)
  have hc (p : l ≠ 0) : byCap l h c :=
    ⟨Nat.pos_of_ne_zero p,ceil_le _ (by have := Nat.pos_of_ne_zero p; positivity)⟩
  have a := ceil_le (g*upperMiss l (f-2)) (show 0 < decimalScale by decide)
  have d := ceil_le (g*upperMiss l (f-3)*(b-2)*h) (show 0 < 3*decimalScale*Y by decide)
  dsimp only [gap,gapOK]
  refine ⟨ceil_le _ (by decide),?_,?_⟩
  · split
    · exact Or.inr a
    · simp only [min_def]
      split
      · exact Or.inr a
      · exact Or.inl (hc (by assumption))
  · by_cases p : l = 0
    · rw [ite_eq_left p,min_def]
      split
      · exact Or.inr (Or.inl le_rfl)
      · exact Or.inr (Or.inr d)
    · rw [ite_eq_right p,min_assoc]
      simp only [min_def]
      split_ifs <;> first | exact Or.inl (hc p) | exact Or.inr (Or.inl le_rfl) | exact Or.inr (Or.inr d)

theorem row_good (l h : ℕ) (k : Range) (first : 0 < k.start) (len : 0 < k.count) :
    k = ⟨(row l h k).j+1,(row l h k).r⟩ ∧ (row l h k).Good l h := by
  have eq : k.start-1+1 = k.start := Nat.sub_add_cancel first
  have a := gap_ok l h k.start (k.start-1+k.count)
  rw [show k.start - 2 = k.start-1-1 by omega,show k.start-3 = k.start-1-2 by omega] at a
  dsimp only [Good,row]
  rw [eq]
  refine ⟨rfl,len,a,?_,?_,?_,?_⟩
  · rw [Nat.mul_comm]; exact ceil_le _ (by decide)
  · rw [Nat.mul_comm _ 10000]; exact ceil_le _ (by decide)
  · rw [Nat.mul_comm _ Y]; exact ceil_le _ (by decide)
  · split
    · exact Or.inl (by assumption)
    · right; rw [Nat.mul_comm _ (Y^2)]; exact ceil_le _ (by decide)

end
end RadiusCollect.Scalar
#print axioms RadiusCollect.Scalar.row_good
