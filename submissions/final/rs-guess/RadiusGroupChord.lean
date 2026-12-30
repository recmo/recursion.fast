import RadiusGroupHistory
import Mathlib.Analysis.Convex.Deriv

namespace RadiusCollect
open RadiusChord Set
noncomputable section

structure Twice (f g h : ℝ → ℝ) : Prop where
  first : ∀ x, HasDerivAt f (g x) x
  second : ∀ x, HasDerivAt g (h x) x

variable {f g h : ℝ → ℝ} {l r t C : ℝ}

theorem upper_chord (d : Twice f g h) (lr : l ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hc : 0 ≤ C) (bound : ∀ x ∈ Icc l r, -(2*C) ≤ h x) :
    f (mix t l r) ≤ mix t (f l) (f r) + (r-l)^2*C/4 := by
  let F := fun x => f x + C*(x*x)
  let G := fun x => g x + C*(x+x)
  have first (x : ℝ) : HasDerivAt F (G x) x := by
    simpa [F,G] using! (d.first x).add (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul C)
  have second (x : ℝ) : HasDerivAt G (h x+C*(1+1)) x :=
    (d.second x).add (((hasDerivAt_id' x).add (hasDerivAt_id' x)).const_mul C)
  have cv : ConvexOn ℝ (Icc l r) F := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc l r)
      (fun x _ => (first x).continuousAt.continuousWithinAt)
      (f' := G) (f'' := fun x => h x+C*(1+1))
      (fun x _ => (first x).hasDerivWithinAt)
      (fun x _ => (second x).hasDerivWithinAt) ?_
    intro x hx
    linarith only [bound x (interior_subset hx)]
  have a := cv.2 (left_mem_Icc.mpr lr) (right_mem_Icc.mpr lr)
    (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)
  simp only [F,smul_eq_mul] at a
  unfold mix
  linarith only [a,mul_nonneg (mul_nonneg hc (sq_nonneg (r-l))) (sq_nonneg (2*t-1))]

theorem lower_chord (d : Twice f g h) (lr : l ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hc : 0 ≤ C) (bound : ∀ x ∈ Icc l r, h x ≤ 2*C) :
    mix t (f l) (f r) - (r-l)^2*C/4 ≤ f (mix t l r) := by
  have neg : Twice (fun x => -f x) (fun x => -g x) (fun x => -h x) :=
    ⟨fun x => (d.first x).neg,fun x => (d.second x).neg⟩
  have a := upper_chord neg lr ht ht' hc (fun x hx => neg_le_neg (bound x hx))
  unfold mix at *
  linarith only [a]

end
end RadiusCollect
#print axioms RadiusCollect.lower_chord
