import RadiusBits

namespace RadiusShorten
open RadiusHistory.Deletion
noncomputable section

structure Quote (R : Rates) (v : Terms) (p : Price) (P F e q prev next : ℝ) : Prop where
  odds : 0 < v.odds
  mass : 0 < q
  upper : bits R.rho ≤ P
  lower : F ≤ bits R.factor
  miss : prev ≤ next - bits (1+v.odds)
  pair : p.pair ≤ F + bits (q/e) + next
  late : p.late = (v.beta:ℝ)/U
  first : p.firstClip ≤ P-F
  second : p.secondClip + p.late ≤ F + bits v.odds
  loss : (v.loss:ℝ) ≤ (F + bits v.odds - p.late - p.secondClip) * R.p.k

variable {R : Rates} {v : Terms} {p : Price} {P F e q prev next : ℝ}

theorem Quote.penalty (h : Quote R v p P F e q prev next) (L : ℕ) :
    (if R.p.k ≤ L then (v.loss:ℝ) else 0) ≤
    (F + bits v.odds - p.late - p.secondClip) * (min R.p.k L:ℕ) := by
  split
  · rename_i le
    rw [min_eq_left le]
    exact h.loss
  · exact mul_nonneg (by linarith only [h.second]) (Nat.cast_nonneg _)

theorem Quote.step (h : Quote R v p P F e q prev next) (M L d : ℕ) :
    p.pay R.p.k (↑(L+d:ℕ)) L - P*R.p.k - 7 - (↑(M+d:ℕ))*next + M*prev ≤
      d * bits (q/e) + increment R v M L d := by
  let A := min R.p.k (L+d)
  let B := min R.p.k L
  have ha : A ≤ R.p.k := min_le_left _ _
  have hb : B ≤ L := min_le_right _ _
  have le : A ≤ d+B := by
    unfold A B
    omega
  have a : (A:ℝ) = min (R.p.k:ℝ) (↑(L+d:ℕ)) := Nat.cast_min _ _
  have b : (B:ℝ) = min (R.p.k:ℝ) L := Nat.cast_min _ _
  unfold Price.pay increment
  dsimp only
  rw [← a,← b,Nat.cast_sub ha,Nat.cast_sub le,Nat.cast_sub hb,← h.late]
  have low := mul_le_mul_of_nonneg_left h.lower (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr le))
  have high := mul_le_mul_of_nonneg_left h.upper (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr ha))
  have pen := h.penalty L
  change _ ≤ _ * (B:ℝ) at pen
  change p.pair * _ + _ + _ + _ - _ - _ - _ + _ ≤
    _ + ((B:ℝ) * _ - _ - ((R.p.k:ℝ) - A)*_ + (↑(d+B:ℕ)-(A:ℝ))*_ +
      p.late*((L:ℝ)-B) - _ - _)
  simp only [Nat.cast_add] at low ⊢
  linarith only [pen,low,high,mul_le_mul_of_nonneg_right h.first (Nat.cast_nonneg A),
    mul_le_mul_of_nonneg_right h.pair (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_left h.miss (Nat.cast_nonneg M)]

end
end RadiusShorten
#print axioms RadiusShorten.Quote.step
