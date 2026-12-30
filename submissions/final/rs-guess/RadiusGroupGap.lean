import RadiusGroupTicks

namespace RadiusCollect
open RadiusHistory.TiltFloor
noncomputable section

def byCap (l h e : ℕ) := 0 < l ∧ (h-l)^2*decimalScale ≤ 4*l^2*e

def baseOK (l h b g : ℕ) := (h-l)^2*b*(b-1) ≤ 8*10^9*g

def gapOK (l h b g u v e f : ℕ) :=
  baseOK l h b g ∧
  (byCap l h e ∨ g*u ≤ decimalScale*e) ∧
  (byCap l h f ∨ g ≤ f ∨ g*v*(b-2)*h ≤ 3*decimalScale*Y*f)

variable {l h b g u v e f : ℕ}

theorem gap_cap (lh : l ≤ h) (a : byCap l h e) (z : ℝ) :
    (coord h-coord l)^2*capped (coord l) z/4 ≤ units e := by
  have p := RadiusHistory.Band.coord_pos a.1
  have upper : capped (coord l) z ≤ 1/(coord l)^2 := by
    rw [capped,ite_eq_left p]
    exact min_le_right _ _
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left upper
    (sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  have t := Nat.cast_le (α:=ℝ) |>.mpr a.2
  push_cast [Nat.cast_sub lh] at t
  have pl := a.1
  unfold units decimalScale coord RadiusHistory.TiltFloor.coord Y
  unfold decimalScale at t
  field_simp
  linarith only [t]

theorem gap_base (lh : l ≤ h) (a : baseOK l h b g) :
    (coord h-coord l)^2*pairs b/8 ≤ units g := by
  have t := Nat.cast_le (α:=ℝ) |>.mpr a
  push_cast [Nat.cast_sub lh] at t
  unfold coord RadiusHistory.TiltFloor.coord Y pairs units decimalScale
  linarith only [t]

theorem capped_le (l z : ℝ) : capped l z ≤ z := by
  unfold capped
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem gaps (lh : l ≤ h) (fit : h ≤ Y) (i : ℕ)
    (miss2 : (1-coord l)^(i-2) ≤ units u) (miss3 : (1-coord l)^(i-3) ≤ units v)
    (a : gapOK l h b g u v e f) :
    err2 (coord l) (coord h) i b ≤ units e ∧ err3 (coord l) (coord h) i b ≤ units f := by
  have p : 0 ≤ 1-coord l := sub_nonneg.mpr ((RadiusHistory.Band.coord_mono
    (lh.trans fit)).trans (by norm_num [RadiusHistory.TiltFloor.coord,Y]))
  have q : 0 ≤ coord h := by unfold coord RadiusHistory.TiltFloor.coord Y; positivity
  have w : 0 ≤ units g := div_nonneg (Nat.cast_nonneg _) decimal_pos.le
  have base := gap_base lh a.1
  have raw (z : ℝ) := mul_le_mul_of_nonneg_left
    (capped_le (coord l) z) (sq_nonneg (coord h-coord l))
  constructor
  · rcases a.2.1 with hcap|test
    · exact gap_cap lh hcap _
    have prod := mul_le_mul base miss2 (by positivity) w
    have e2 : units g * units u ≤ units e := by
      have t := Nat.cast_le (α:=ℝ) |>.mpr test
      push_cast at t
      unfold units decimalScale
      unfold decimalScale at t
      push_cast at t ⊢
      linarith only [t]
    unfold err2 E2
    linarith only [prod.trans e2,raw (pairs b*(1-coord l)^(i-2)/2)]
  · rcases a.2.2 with hcap|test|test
    · exact gap_cap lh hcap _
    · have h3 := (capped_le (coord l) _).trans
        (min_le_left (pairs b/2) (pairs b*(b-2:ℕ)*coord h*(1-coord l)^(i-3)/6))
      have mono : units g ≤ units f :=
        div_le_div_of_nonneg_right (by exact_mod_cast test) decimal_pos.le
      unfold err3 E3
      linarith only [base,mono,mul_le_mul_of_nonneg_left h3 (sq_nonneg (coord h-coord l))]
    · have prod := mul_le_mul_of_nonneg_right (mul_le_mul base miss3 (by positivity) w)
        (by positivity : 0 ≤ ((b-2:ℕ):ℝ)*coord h)
      have e3 : units g * units v * (((b-2:ℕ):ℝ)*coord h) ≤ 3*units f := by
        have t := Nat.cast_le (α:=ℝ) |>.mpr test
        push_cast at t
        unfold units decimalScale coord RadiusHistory.TiltFloor.coord Y
        unfold decimalScale Y at t
        push_cast at t ⊢
        linarith only [t]
      have h3 := (capped_le (coord l) _).trans
        (min_le_right (pairs b/2) (pairs b*(b-2:ℕ)*coord h*(1-coord l)^(i-3)/6))
      unfold err3 E3
      linarith only [prod.trans e3,mul_le_mul_of_nonneg_left h3 (sq_nonneg (coord h-coord l))]

end
end RadiusCollect
#print axioms RadiusCollect.gaps
