import RadiusL2Coin

namespace RadiusL2
open Finset RadiusHistory RadiusHistory.Deletion
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] (s : α → Finset ι) {w : α → ℝ}

def flag (j : ι) (u : α) : ℝ := if j ∈ s u then 1 else 0
def late (j : ι) (r : ℕ) (xs : List α) : ℝ :=
  if r ≤ Deletion.count (xs.map s) j then 1 else 0

def chance (w : α → ℝ) (n : ℕ) (j : ι) (r : ℕ) := iid w n (late s j r)

omit [Fintype α] in
theorem shift (u : α) (j : ι) (r : ℕ) (xs : List α) :
    late s j r (u::xs) = late s j (if j ∈ s u then r-1 else r) xs := by
  by_cases h : j ∈ s u <;> simp [late,Deletion.count,h]

theorem inc_chance (hw : ∀ a, 0 ≤ w a) (n : ℕ) (j : ι) (r : ℕ) :
    0 ≤ chance s w n j (r-1) - chance s w n j r := by
  apply sub_nonneg.mpr
  apply iid_mono hw
  intro xs _
  unfold late
  split_ifs <;> norm_num
  omega

theorem step_chance (w : α → ℝ) (n : ℕ) (j : ι) (r : ℕ) (u : α) :
    chance s w n j (if j ∈ s u then r-1 else r) =
    (chance s w n j (r-1)-chance s w n j r)*flag s j u + chance s w n j r := by
  by_cases h : j ∈ s u <;> simp [h,flag]

theorem next_chance (mass : ∑ u, w u = 1) (n : ℕ) (j : ι) (r : ℕ) :
    chance s w (n+1) j r =
      (chance s w n j (r-1)-chance s w n j r)*avg w (flag s j) + chance s w n j r := by
  unfold chance
  rw [iid,← affine mass]
  apply congrArg (avg w)
  funext u
  simp only [shift]
  exact step_chance s w n j r u

theorem covariance (hw : ∀ a, 0 ≤ w a) (mass : ∑ u, w u = 1)
    (j k : ι) {x y q : ℝ} (ex : avg w (flag s j) = x) (ey : avg w (flag s k) = y)
    (eq : avg w (fun u => flag s j u*flag s k u) = q)
    (hx : 0 < x) (hy : 0 < y) (n r t : ℕ) :
    2*iid w n (fun xs => late s j r xs*late s k t xs) ≤
      budget x y q (chance s w n j r) (chance s w n k t) := by
  have binary (i : ι) (u : α) : flag s i u = 0 ∨ flag s i u = 1 := by
    unfold flag
    split <;> simp
  have cap (i : ι) : avg w (flag s i) ≤ 1 := by
    apply le_trans _ (avg_one mass 1).le
    exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
      (by rcases binary i u with h|h <;> simp [h]) (hw u)
  have qx : q ≤ x := by
    rw [← eq,← ex]
    apply sum_le_sum
    intro u _
    apply mul_le_mul_of_nonneg_left _ (hw u)
    dsimp only [flag]
    split_ifs <;> norm_num
  have qy : q ≤ y := by
    rw [← eq,← ey]
    apply sum_le_sum
    intro u _
    apply mul_le_mul_of_nonneg_left _ (hw u)
    dsimp only [flag]
    split_ifs <;> norm_num
  have qn : 0 ≤ q := by
    rw [← eq]
    apply sum_nonneg
    intro u _
    apply mul_nonneg (hw u)
    dsimp only [flag]
    split_ifs <;> norm_num
  induction n generalizing r t with
  | zero =>
    simp only [chance,iid,budget,spread,late]
    split_ifs <;> simp
  | succ n ih =>
    rw [iid,← Law.avg_mul,next_chance s mass,next_chance s mass,ex,ey]
    apply le_trans _ (coin_step mass _ _ (binary j) (binary k) ex ey eq hx hy qx qy qn
      (ex ▸ cap j) (ey ▸ cap k) _ _ _ _ (inc_chance s hw n j r) (inc_chance s hw n k t))
    apply sum_le_sum
    intro u _
    apply mul_le_mul_of_nonneg_left _ (hw u)
    simp only [shift,← step_chance]
    exact ih _ _

end
end RadiusL2
#print axioms RadiusL2.covariance
