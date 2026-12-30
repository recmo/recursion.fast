import RadiusPairIncome
import RadiusAuxLines

namespace RadiusHistory.AuxDebit.PairCheck
noncomputable section

def first (c l h : ℕ) :=
  (M^3-(point c l).highDef-(point c h).prior)/grid
def last (c h : ℕ) := index (M^3-(point c h).lowDef)
def later (b t l h : ℕ) := index ((point t h).prior-(M^3-(point b l).highDef))

theorem grid_eq : grid = step*M^2 := by decide +kernel
theorem grid_pos : 0 < grid := by decide +kernel

theorem index_cap {n : ℕ} (h : n ≤ M^3) : index n ≤ 1024 := by
  apply Nat.le_of_lt_succ
  change (n+grid-1)/grid < 1025
  rw [Nat.div_lt_iff_lt_mul grid_pos]
  have eq : M^3 = 1024*grid := by decide +kernel
  have g := grid_pos
  omega

theorem upper_index {z : ℝ} {a : ℕ} (le : (M:ℝ)^3*z ≤ a) :
    z ≤ coord (index a * step) := by
  have up : (a:ℝ) ≤ (index a:ℝ)*grid := Floor.up grid_pos
  rw [grid_eq,Nat.cast_mul,Nat.cast_pow] at up
  apply (le_div_iff₀ pos).mpr
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_left _ (pow_pos pos 2)
  linarith only [le,up]

theorem lower_index {z : ℝ} {a b : ℕ} (le : (a:ℝ)-b ≤ (M:ℝ)^3*z) :
    coord ((a-b)/grid * step) ≤ max 0 z := by
  have h : (↑(a-b:ℕ):ℝ) ≤ (M:ℝ)^3*max 0 z :=
    clipped (mul_nonneg (by positivity) (le_max_left _ _))
      (le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
  have d : (↑((a-b)/grid:ℕ):ℝ)*grid ≤ (↑(a-b:ℕ):ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (a-b) grid
  rw [grid_eq,Nat.cast_mul,Nat.cast_pow] at d
  apply (div_le_iff₀ pos).mpr
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_left _ (pow_pos pos 2)
  rw [grid_eq]
  linarith only [h,d]

theorem prior (t h : ℕ) (ht : 2 ≤ t) (hm : h ≤ M) :
    (M:ℝ)^3*hit (t-2) (coord h) ≤ (point t h).prior ∧ (point t h).prior ≤ M^3 := by
  have a := (enclose (t-2) h hm).prev
  rw [Nat.sub_add_cancel ht] at a
  exact ⟨a,Nat.sub_le _ _⟩

theorem enclose_hit (t z : ℕ) (ht : 2 ≤ t) (hz : z ≤ M) :
    let a := point t z
    (↑(M^3-a.highDef:ℕ):ℝ) ≤ (M:ℝ)^3 * hit (t-1) (coord z) ∧
    (M:ℝ)^3 * hit (t-1) (coord z) ≤ ↑(M^3-a.lowDef:ℕ) := by
  have e := hit_points (t-2) z hz
  rw [Nat.sub_add_cancel ht,show t-2+1=t-1 by omega] at e
  exact e

variable {l h c b t : ℕ}

theorem early_bounds (lh : l ≤ h) (hm : h ≤ M) (hc : 2 ≤ c) :
    coord (first c l h * step) ≤ max 0 (hit (c-1) (coord l)-hit (c-2) (coord h)) ∧
    hit (c-1) (coord h) ≤ coord (last c h * step) := by
  refine ⟨lower_index ?_,upper_index (enclose_hit c h hc hm).2⟩
  rw [mul_sub]
  exact sub_le_sub (enclose_hit c l hc (lh.trans hm)).1 (prior c h hc hm).1

theorem early_order (lh : l ≤ h) (hm : h ≤ M) (hc : 2 ≤ c) :
    first c l h ≤ last c h ∧ last c h ≤ 1024 := by
  have e := early_bounds lh hm hc
  have ch : coord h ≤ 1 := (div_le_one pos).mpr (by exact_mod_cast hm)
  have nn := (nonnegative ch (c-1)).1
  have mon : hit (c-1) (coord l) ≤ hit (c-1) (coord h) :=
    hit_increasing _ (by unfold coord; positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast lh) pos.le) ch
  have le := e.1.trans ((max_le nn
    ((sub_le_self _ (nonnegative ch (c-2)).1).trans mon)).trans e.2)
  have cmp := (div_le_div_iff_of_pos_right pos).mp le
  have imp : first c l h * step ≤ last c h * step := by exact_mod_cast cmp
  exact ⟨Nat.le_of_mul_le_mul_right imp (by decide : 0 < step),index_cap (Nat.sub_le _ _)⟩

theorem late_bounds (lh : l ≤ h) (hm : h ≤ M) (hb : 2 ≤ b) (ht : 2 ≤ t) :
    hit (t-2) (coord h)-hit (b-1) (coord l) ≤ coord (later b t l h * step) ∧
    later b t l h ≤ 1024 := by
  have hprev := prior t h ht hm
  refine ⟨upper_index (upper_from ?_),index_cap ((Nat.sub_le _ _).trans hprev.2)⟩
  rw [mul_sub]
  exact sub_le_sub hprev.1 (enclose_hit b l hb (lh.trans hm)).1

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.early_order
#print axioms RadiusHistory.AuxDebit.PairCheck.late_bounds
