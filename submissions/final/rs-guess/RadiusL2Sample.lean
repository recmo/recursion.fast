import RadiusL2Variance
import Mathlib.Data.Fintype.Prod

namespace RadiusL2
open Finset RadiusHistory RadiusHistory.Deletion
noncomputable section

variable {α ι : Type} [Fintype α] {w : α → ℝ}

structure Sample (w : α → ℝ) (n : ℕ) where
  B : Type
  finite : Fintype B
  weights : B → ℝ
  path : B → List α
  nn : ∀ i, 0 ≤ weights i
  mass : ∑ i, weights i = 1
  law : ∀ g : List α → ℝ, avg weights (fun i => g (path i)) = iid w n g

attribute [instance] Sample.finite

def sample (hw : ∀ a, 0 ≤ w a) (mass : ∑ a, w a = 1) : (n : ℕ) → Sample w n
  | 0 => {
      B := Unit
      finite := inferInstance
      weights := fun _ => 1
      path := fun _ => []
      nn := fun _ => le_rfl.trans zero_le_one
      mass := by simp
      law := by intro; simp [avg,iid] }
  | n+1 =>
    let S := sample hw mass n
    { B := α × S.B
      finite := inferInstance
      weights := fun i => w i.1*S.weights i.2
      path := fun i => i.1 :: S.path i.2
      nn := fun i => mul_nonneg (hw _) (S.nn _)
      mass := by simp [Fintype.sum_prod_type,← mul_sum,S.mass,mass]
      law := by
        intro g
        rw [iid]
        unfold avg
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro a _
        dsimp only
        rw [← S.law]
        simp only [avg,mul_sum,mul_assoc] }

theorem chance_range (hw : ∀ a, 0 ≤ w a) (mass : ∑ a, w a = 1)
    (s : α → Finset ι) (n : ℕ) (j : ι) (r : ℕ) :
    chance s w n j r ∈ Set.Icc (0:ℝ) 1 := by
  let S := sample hw mass n
  unfold chance
  rw [← S.law]
  constructor
  · apply sum_nonneg
    intro i _
    apply mul_nonneg (S.nn i)
    dsimp only [late]
    split <;> simp
  apply le_trans _ (avg_one S.mass 1).le
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (S.nn i)
  dsimp only [late]
  split <;> simp

end
end RadiusL2
