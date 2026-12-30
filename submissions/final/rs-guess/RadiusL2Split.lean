import RadiusHistory
import RadiusL2Size

namespace RadiusL2
open Finset RadiusHistory RadiusHistory.Law
noncomputable section
variable {ι : Type} [Fintype ι] {w : ι → ℝ}

theorem weighted_sq (hw : ∀ i, 0 ≤ w i) (p d : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (avg w (fun i => p i * d i))^2 ≤ avg w p * avg w (fun i => p i * (d i)^2) := by
  let r := fun i => w i * p i
  have hr (i) : 0 ≤ r i := mul_nonneg (hw i) (hp i)
  let C := ∑ i, r i
  let X := ∑ i, r i * d i
  let V := ∑ i, r i * d i ^ 2
  have step (t : ℝ) : 0 ≤ C*t^2 - X*(2*t) + V := by
    unfold C X V
    rw [sum_mul,sum_mul,← sum_sub_distrib,← sum_add_distrib]
    apply sum_nonneg
    intro i _
    convert mul_nonneg (hr i) (sq_nonneg (d i-t)) using 1
    ring
  have h : 0 ≤ ∑ i, (C*(r i*d i^2) - (2*X)*(r i*d i) + V*r i) := by
    apply sum_nonneg
    intro i _
    convert mul_nonneg (hr i) (step (d i)) using 1
    ring
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at h
  change 0 ≤ C*V - 2*X*X + V*C at h
  simp only [avg,← mul_assoc]
  change X^2 ≤ C*V
  linarith

theorem avg_one (mass : ∑ i, w i = 1) (z : ℝ) : avg w (fun _ => z) = z := by
  simp only [avg,← sum_mul,mass,one_mul]

theorem split (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (p v : ι → ℝ) (a J z : ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hv : ∀ i, v i ≤ 1)
    (hi : ∀ i, 0 < p i → z ≤ v i) (lo : ∀ i, p i < 1 → v i ≤ z)
    (floor : a ≤ avg w p) :
    (avg w v-a)^2 ≤ avg w (fun i =>
      (v i-a)^2 - ((1-J)*p i + a*(1-p i))*(v i-z)^2) +
      max 0 (avg w p-J)*(1-z)^2 := by
  let q := fun i => 1-p i
  have hq (i) : 0 ≤ q i := sub_nonneg.mpr (hp i).2
  let X := avg w (fun i => p i * (v i-z))
  let Y := avg w (fun i => q i * (z-v i))
  let V := avg w (fun i => p i * (v i-z)^2)
  let W := avg w (fun i => q i * (v i-z)^2)
  have xp : 0 ≤ X := by
    apply sum_nonneg
    intro i _
    apply mul_nonneg (hw i)
    rcases (hp i).1.eq_or_lt with h|h
    · simp [← h]
    exact mul_nonneg h.le (sub_nonneg.mpr (hi i h))
  have yp : 0 ≤ Y := by
    apply sum_nonneg
    intro i _
    apply mul_nonneg (hw i)
    rcases (hp i).2.eq_or_lt with h|h
    · simp [q,h]
    exact mul_nonneg (hq i) (sub_nonneg.mpr (lo i h))
  have vp : 0 ≤ V := sum_nonneg fun i _ =>
    mul_nonneg (hw i) (mul_nonneg (hp i).1 (sq_nonneg _))
  have wp : 0 ≤ W := sum_nonneg fun i _ =>
    mul_nonneg (hw i) (mul_nonneg (hq i) (sq_nonneg _))
  have cap : V ≤ (1-z)^2 := by
    apply le_trans _ (avg_one mass ((1-z)^2)).le
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    dsimp only
    rcases (hp i).1.eq_or_lt with h|h
    · rw [← h,zero_mul]
      exact sq_nonneg _
    apply le_trans (mul_le_of_le_one_left (sq_nonneg _) (hp i).2)
    exact pow_le_pow_left₀ (sub_nonneg.mpr (hi i h)) (sub_le_sub (hv i) (le_refl z)) 2
  have xx : X^2 ≤ avg w p * V := weighted_sq hw p _ (fun i => (hp i).1)
  have yy := weighted_sq hw q (fun i => z-v i) hq
  simp only [sub_sq_comm z (v _)] at yy
  unfold q at yy
  rw [avg_sub w (fun _ => 1) p,avg_one mass] at yy
  change Y^2 ≤ (1-avg w p)*W at yy
  have diff : X-Y = avg w v-z := by
    unfold X Y
    rw [← avg_sub]
    conv_rhs => rhs; rw [← avg_one mass z]
    rw [← avg_sub]
    congr 1
    funext i
    unfold q
    ring
  have save : avg w (fun i => ((1-J)*p i + a*(1-p i))*(v i-z)^2) =
      avg w (fun i => (v i-z)^2) - J*V - (1-a)*W := by
    unfold V W
    rw [← avg_mul,← avg_mul,← avg_sub,← avg_sub]
    congr 1
    funext i
    unfold q
    ring
  rw [avg_sub,save,center mass v a,center mass v z,← diff]
  have e := mul_le_mul_of_nonneg_left cap (le_max_left 0 (avg w p-J))
  have f := mul_le_mul_of_nonneg_right (le_max_right 0 (avg w p-J)) vp
  linarith only [xx,yy,e,f,mul_nonneg xp yp,mul_le_mul_of_nonneg_right floor wp]

end
end RadiusL2
