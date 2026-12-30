import RadiusL2Mix
import RadiusBits

namespace RadiusL2
open Finset RadiusShorten
noncomputable section

def slope (k h : ℕ) := bits ((h:ℝ)/(h-k))
def drop (k h : ℕ) := slope k h - slope k (h+1)
def capped (k h : ℕ) (c : ℝ) := c-k-max 0 (c-h)

def basis (k m : ℕ) (c : ℝ) :=
  slope k m*(c-k) + ∑ h ∈ Ico (k+1) m, drop k h*capped k h c

theorem drop_nonneg {k h : ℕ} (e : k < h) : 0 ≤ drop k h := by
  have a : (k:ℝ) < h := by exact_mod_cast e
  have b : (k:ℝ) < (↑(h+1:ℕ):ℝ) := by exact_mod_cast (show k < h+1 by omega)
  have x := sub_pos.mpr a
  have y := sub_pos.mpr b
  have z : (0:ℝ) < h := lt_of_le_of_lt (by positivity) a
  unfold drop slope
  apply sub_nonneg.mpr
  rw [bits_le (by positivity) (by positivity),div_le_div_iff₀ y x,Nat.cast_succ]
  linarith only [Nat.cast_nonneg (α:=ℝ) k]

theorem choose_step {k m : ℕ} (h : k ≤ m) :
    bits ((m+1).choose k) = bits (m.choose k) + slope k (m+1) := by
  have pos : 0 < (m.choose k:ℝ) := by exact_mod_cast Nat.choose_pos h
  have a : (k:ℝ) < (↑(m+1:ℕ):ℝ) := by exact_mod_cast (show k < m+1 by omega)
  have d := sub_pos.mpr a
  have eq : ((m+1).choose k:ℝ) = (m.choose k:ℝ) * ((m+1:ℕ):ℝ) / (((m+1:ℕ):ℝ)-k) := by
    apply (eq_div_iff d.ne').mpr
    rw [← Nat.cast_sub (show k ≤ m+1 by omega)]
    exact_mod_cast (Nat.choose_mul_succ_eq m k).symm
  rw [eq,mul_div_assoc,bits_mul pos (by positivity)]
  rfl

theorem basis_step {k m : ℕ} (e : k < m) (c : ℝ) :
    basis k (m+1) c = basis k m c - drop k m * max 0 (c-m) := by
  unfold basis
  rw [sum_Ico_succ_top e]
  unfold capped drop
  ring

theorem basis_same {k m c : ℕ} (e : k < m) (h : c ≤ m) :
    basis k (m+1) c = basis k m c := by
  rw [basis_step e,max_eq_left (sub_nonpos.mpr (by exact_mod_cast h)),mul_zero,sub_zero]

theorem basis_last {k m : ℕ} (e : k < m) :
    basis k (m+1) (↑(m+1:ℕ)) = basis k m m + slope k (m+1) := by
  have same (h : ℕ) (hh : h ∈ Ico (k+1) m) :
      capped k h (↑(m+1:ℕ)) = capped k h m := by
    have le : (h:ℝ) ≤ m := by exact_mod_cast (mem_Ico.mp hh).2.le
    unfold capped
    rw [Nat.cast_succ,max_eq_right (by linarith : 0 ≤ (m:ℝ)+1-h),
      max_eq_right (sub_nonneg.mpr le)]
    ring
  rw [basis_step e]
  unfold basis
  rw [sum_congr rfl (fun h hh => congrArg (drop k h * ·) (same h hh)),Nat.cast_succ,
    max_eq_right (by linarith : 0 ≤ (m:ℝ)+1-m)]
  unfold drop
  ring

theorem basis_eq {k m c : ℕ} (e : k < m) (lo : k ≤ c) (hi : c ≤ m) :
    basis k m c = bits (c.choose k) := by
  induction m, e using Nat.le_induction generalizing c with
  | base =>
    rcases lo.eq_or_lt with h|h
    · subst c
      simp [basis,bits_one]
    have eq : c = k+1 := by omega
    subst c
    rw [choose_step (le_refl k)]
    simp [basis,bits_one]
  | succ m hm ih =>
    rcases hi.eq_or_lt with h|h
    · subst c
      rw [basis_last hm,ih (show k ≤ m by omega) le_rfl,choose_step (show k ≤ m by omega)]
    rw [basis_same hm (by omega),ih lo (by omega)]

end
end RadiusL2
#print axioms RadiusL2.basis_eq
