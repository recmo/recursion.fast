import RadiusAuxBlocks

namespace RadiusHistory.AuxDebit
noncomputable section

def accepted (M L X D : Nat) :=
  Nat.ble (Nat.mul M M) (Nat.mul (Nat.mul (Nat.mul 16 L) D) (Nat.add X D))

def pair (M L X Y U W : Nat) :=
  Nat.ble X Y && Nat.ble W U && accepted M L X U && accepted M L Y W

variable {M L X Y U W : ℕ}

theorem scale (hm : 0 < M) (hl : 0 < L) (test : accepted M L X U = true) :
    1/(L:ℝ)/4 ≤ 4*((U:ℝ)/M)*((X:ℝ)/M+(U:ℝ)/M) := by
  have a : M*M ≤ 16*L*U*(X+U) := Nat.ble_eq.mp test
  have b : (M:ℝ)*M ≤ 16*(L:ℝ)*U*(X+U) := by exact_mod_cast a
  field_simp
  nlinarith only [b]

def slopeWord (X Y U W : ℕ) :=
  min 16777216 (16777216*(U-W)/(Y-X))

def slope (X Y U W : ℕ) : ℝ := (slopeWord X Y U W:ℝ)/16777216

theorem slope_cap : slope X Y U W ≤ 1 := by
  unfold slope
  rw [div_le_one (by norm_num : (0:ℝ) < 16777216)]
  exact_mod_cast (show slopeWord X Y U W ≤ 16777216 from min_le_left _ _)

/-- Anchor the rounded line at its left endpoint. At the right endpoint
the debit can only increase, even when both endpoints coincide. -/
theorem anchored (hm : 0 < M) (xy : X ≤ Y) (wu : W ≤ U) :
    (W:ℝ)/M ≤ U/(M:ℝ) + slope X Y U W * (X/(M:ℝ)) - slope X Y U W * (Y/(M:ℝ)) := by
  have n : slopeWord X Y U W * (Y-X) ≤ 16777216*(U-W) :=
    (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have r : (slopeWord X Y U W:ℝ)*((Y-X:ℕ):ℝ) ≤ 16777216*((U-W:ℕ):ℝ) := by
    exact_mod_cast n
  rw [Nat.cast_sub xy,Nat.cast_sub wu] at r
  unfold slope
  field_simp
  linarith only [r]

def line (hm : 0 < M) (hl : 0 < L) (ok : pair M L X Y U W = true) :
    Line (1/(L:ℝ)/4) where
  u := X/(M:ℝ)
  v := Y/(M:ℝ)
  c := U/(M:ℝ) + slope X Y U W * (X/(M:ℝ))
  s := slope X Y U W
  slope := by unfold slope; positivity
  endpoints := by
    simp only [pair,Bool.and_eq_true,Nat.ble_eq] at ok
    intro x h
    rcases h with rfl|rfl
    · rw [add_sub_cancel_right]
      exact ⟨by positivity,scale hm hl ok.1.2⟩
    · have h := anchored hm ok.1.1.1 ok.1.1.2
      exact ⟨le_trans (by positivity) h, (scale hm hl ok.2).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num))
          (add_le_add_right h _) (by positivity)
          (mul_nonneg (by norm_num) (le_trans (by positivity) h)))⟩

def unit : Nat := 97656250000

def entry (t i : Nat) := Nat.mod (Nat.shiftRight t (Nat.mul i 44)) (2^44)

def validAt (t L i : Nat) :=
  accepted 100000000000000 L (Nat.mul i unit) (entry t i) &&
    Nat.ble (entry t i) (entry t (Nat.sub i 1))

def validTable (t L n : Nat) :=
  Nat.rec (motive := fun _ => Bool) true (fun i a => a && validAt t L i) n

theorem at_index {t n : ℕ} (ok : validTable t L n = true) (i : ℕ) (hi : i < n) :
    validAt t L i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp ok
    by_cases h : i = n
    · exact h.symm ▸ hr
    · exact ih hl (by omega)

theorem table_pair {t i j : ℕ} (ok : validTable t L 1025 = true)
    (lo : i ≤ j) (hi : j ≤ 1024) :
    pair 100000000000000 L (i*unit) (j*unit) (entry t i) (entry t j) = true := by
  have good (k : ℕ) (hk : k ≤ 1024) := at_index ok k (by omega)
  simp only [validAt,Bool.and_eq_true,Nat.ble_eq] at good
  simp only [pair,Bool.and_eq_true,Nat.ble_eq]
  refine ⟨⟨⟨Nat.mul_le_mul_right _ lo,?_⟩,(good i (lo.trans hi)).1⟩,(good j hi).1⟩
  induction j,lo using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact le_trans (good (j+1) hi).2 (ih (by omega))

end
end RadiusHistory.AuxDebit
#print axioms RadiusHistory.AuxDebit.line
#print axioms RadiusHistory.AuxDebit.table_pair
