import RadiusEnvelope
import RadiusHistory

namespace RadiusChord
open Real RadiusHistory Finset
noncomputable section

theorem point {D : ℕ} {r : ℝ} (hd : 0 < D) (hr : 1 < r) (x a : ℝ) :
    a - price D r a * exp (-(D*log r)*x) ≤ min x a := by
  let L := D * log r
  have pos : 0 < L := mul_pos (by positivity) (log_pos hr)
  change a - exp (L*a)/(exp 1*L) * exp (-L*x) ≤ _
  apply le_min
  · have h := Real.add_one_le_exp (L*a + -L*x - 1)
    rw [Real.exp_sub,Real.exp_add] at h
    rw [sub_le_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [(le_div_iff₀ (exp_pos 1)).mp h]
  · exact sub_le_self _ (by positivity)

variable {α : Type} [Fintype α] {w : α → ℝ} {a η : ℝ} {D : ℕ}

theorem variance_clip (mass : ∑ u, w u = 1) (pos : ∀ u, 0 ≤ w u)
    (X : α → ℝ)
    (hv : avg w (fun u => (X u-avg w X)^2) ≤ η*avg w X*(1-avg w X))
    (z : ℝ) (hz : 0 ≤ gap a (avg w X) z)
    (test : (avg w X-a)^2+η*avg w X*(1-avg w X) ≤ gap a (avg w X) z ^ 2) :
    z ≤ avg w (fun u => min (X u) a) := by
  let Y := fun u => X u+a-2*min (X u) a
  have sq (u : α) : (Y u)^2 = (X u-a)^2 := by
    unfold Y
    rcases le_total (X u) a with h|h
    · rw [min_eq_left h]; ring
    · rw [min_eq_right h]; ring
  have h := center mass Y 0
  simp only [sub_zero,sq] at h
  have nn : 0 ≤ avg w (fun u => (Y u - avg w Y)^2) :=
    sum_nonneg (fun u _ => mul_nonneg (pos u) (sq_nonneg _))
  have ok : (avg w Y)^2 ≤ gap a (avg w X) z ^ 2 := by
    linarith only [h,center mass X a,nn,hv,test]
  have e : avg w Y = avg w X+a-2*avg w (fun u => min (X u) a) := by
    unfold Y
    rw [Law.avg_sub,Law.avg_mul]
    simpa using congrArg (· - 2*avg w (fun u => min (X u) a)) (affine mass X 1 a)
  have he : avg w Y ≤ gap a (avg w X) z := by nlinarith
  unfold gap at he
  linarith only [he,e]

theorem flip_mean (mass : ∑ u, w u = 1) (X : α → ℝ) (f : Bool) :
    avg w (fun u => flip f (X u)) = flip f (avg w X) := by
  cases f
  · rfl
  · simp [avg,flip,mul_sub,sum_sub_distrib,mass]

theorem clipped_mean (mass : ∑ u, w u = 1) (X : α → ℝ) (f : Bool) (a : ℝ) :
    avg w (fun u => min (flip f (X u)) (flip f a)) =
      shift f a (avg w X) (avg w (fun u => min (X u) a)) := by
  cases f
  · rfl
  · have e (u : α) : min (1-X u) (1-a) = min (X u) a + (1-a) - X u := by
      rcases le_total (X u) a with h|h
      · rw [min_eq_right (by linarith),min_eq_left h]; ring
      · rw [min_eq_left (by linarith),min_eq_right h]; ring
    simp only [flip,shift,ite_true,e]
    rw [Law.avg_sub]
    have h := affine mass (fun u => min (X u) a) 1 (1-a)
    simp only [one_mul] at h
    rw [h]; ring

theorem clipping (mass : ∑ u, w u = 1) (pos : ∀ u, 0 ≤ w u)
    (X : α → ℝ) (hd : 0 < D)
    (hv : avg w (fun u => (X u-avg w X)^2) ≤ η*avg w X*(1-avg w X))
    (moment : ∀ f r, 1 < r →
      avg w (fun u => exp (-(D*log r)*flip f (X u))) ≤ base r (flip f (avg w X)) ^ D) :
    Envelope a η D (avg w X) (avg w (fun u => min (X u) a)) := by
  refine ⟨variance_clip mass pos X hv,?_⟩
  intro f r hr
  rw [← clipped_mean mass X]
  let C := price D r (flip f a)
  let Y := fun u => exp (-(D*log r)*flip f (X u))
  have hc : 0 ≤ C := by
    have := log_pos hr
    unfold C price
    positivity
  have lower : avg w (fun u => flip f a-C*Y u) ≤
      avg w (fun u => min (flip f (X u)) (flip f a)) :=
    sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (point hd hr _ _) (pos u))
  apply le_trans _ lower
  rw [Law.avg_sub,Law.avg_mul]
  have const : avg w (fun _ => flip f a) = flip f a := by
    simp [avg,← sum_mul,mass]
  rw [const]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (moment f r hr) hc) _

end
end RadiusChord
#print axioms RadiusChord.clipping
