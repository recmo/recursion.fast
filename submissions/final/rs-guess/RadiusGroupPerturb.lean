import RadiusGroupErrors

namespace RadiusCollect
open RadiusChord Finset
noncomputable section

variable {κ : Type} [Fintype κ] {l h t : ℝ}

/-- The two endpoint vectors use the very same perturbation. -/
def shifted (u : κ → ℝ → ℝ) (l h t x : ℝ) (i : κ) :=
  u i x + residual (u i) l h t

omit [Fintype κ] in
theorem shift_eq (u : κ → ℝ → ℝ) (i : κ) :
    u i (mix t l h) = mix t (shifted u l h t l i) (shifted u l h t h i) := by
  unfold shifted residual mix
  ring

structure Estimate (u : κ → ℝ → ℝ) (l h t L U : ℝ) : Prop where
  bound : ∀ i, -L ≤ residual (u i) l h t ∧ residual (u i) l h t ≤ U

theorem first_estimate (w : Window l h t) (f r : ℕ) :
    Estimate (fun i : Fin r => firstHit (f+i.val)) l h t 0 (err2 l h f (f+r-1)) := by
  constructor
  intro i
  rw [neg_zero]
  exact (errors w (Nat.le_add_right f i.val) (by omega : f+i.val ≤ f+r-1)).1

theorem next_estimate (w : Window l h t) (f r : ℕ) :
    Estimate (fun i : Fin r => nextHit (f+i.val)) l h t
      (err2 l h f (f+r-1)) (3*err3 l h f (f+r-1)) := by
  constructor
  intro i
  exact (errors w (Nat.le_add_right f i.val) (by omega : f+i.val ≤ f+r-1)).2.1

structure End (u : κ → ℝ) (X Y B D : ℝ) : Prop where
  inside : ∀ i, X ≤ u i ∧ u i ≤ Y
  lower : B ≤ ∑ i, u i
  upper : ∑ i, u i ≤ D

variable {u : κ → ℝ → ℝ} {L U X Y B D : ℝ}

theorem Estimate.move (est : Estimate u l h t L U) (x : ℝ)
    (e : End (fun i => u i x) X Y B D) :
    End (shifted u l h t x) (X-L) (Y+U)
      (B-Fintype.card κ*L) (D+Fintype.card κ*U) := by
  have low := sum_le_sum (s:=univ) (fun i _ => (est.bound i).1)
  have high := sum_le_sum (s:=univ) (fun i _ => (est.bound i).2)
  simp only [sum_const,card_univ,nsmul_eq_mul] at low high
  constructor
  · intro i
    rw [shifted,sub_eq_add_neg]
    exact ⟨add_le_add (e.inside i).1 (est.bound i).1,add_le_add (e.inside i).2 (est.bound i).2⟩
  · simp only [shifted,sum_add_distrib,sub_eq_add_neg,← mul_neg]
    exact add_le_add e.lower low
  · simp only [shifted,sum_add_distrib]
    exact add_le_add e.upper high

end
end RadiusCollect
#print axioms RadiusCollect.Estimate.move
