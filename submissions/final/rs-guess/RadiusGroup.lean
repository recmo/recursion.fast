import RadiusHistoryClip

namespace RadiusChord
open RadiusHistory Finset
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {w : ι → ℝ}

theorem square_avg (mass : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i) (x : ι → ℝ) :
    avg w x ^ 2 ≤ avg w (fun i => x i ^ 2) := by
  have h := center mass x 0
  simp only [sub_zero] at h
  rw [h]
  exact le_add_of_nonneg_left (sum_nonneg fun i _ => mul_nonneg (pos i) (sq_nonneg _))

def correction (m z p n : ℝ) := max 0 (max (m-z-p) (z-m-n))

theorem corrected (mass : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i) (m p n : ι → ℝ)
    (hp : avg w p ≤ 0) (hn : avg w n ≤ 0) (z : ℝ) :
    (avg w m-z)^2 ≤ avg w (fun i => (correction (m i) z (p i) (n i))^2) := by
  let R := fun i => correction (m i) z (p i) (n i)
  have plus : avg w (fun i => m i-z-p i) ≤ avg w R :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (le_trans (le_max_left _ _) (le_max_right _ _)) (pos i)
  have minus : avg w (fun i => z-m i-n i) ≤ avg w R :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (le_trans (le_max_right _ _) (le_max_right _ _)) (pos i)
  have const : avg w (fun _ => z) = z := by simp [avg,← sum_mul,mass]
  rw [Law.avg_sub,Law.avg_sub,const] at plus minus
  apply le_trans _ (square_avg mass pos R)
  have e : |avg w m-z| ≤ avg w R := abs_le.mpr ⟨by linarith,by linarith⟩
  nlinarith only [sq_abs (avg w m-z),pow_le_pow_left₀ (abs_nonneg _) e 2]

theorem sum_avg (w : ι → ℝ) (x : κ → ι → ℝ) :
    ∑ i, avg w (x i) = avg w (fun j => ∑ i, x i j) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

/-- m is the group mean at each site. A sum identity suffices even
for an empty group, so no division by a group length is needed. -/
theorem group_square (mass : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i)
    (u : κ → ι → ℝ) (m p n : ι → ℝ)
    (mean : ∀ j, ∑ i, u i j = Fintype.card κ * m j)
    (hp : avg w p ≤ 0) (hn : avg w n ≤ 0) (z : ℝ) :
    ∑ i, (avg w (u i))^2 ≤
      Fintype.card κ * (2*z*avg w m-z^2 +
        avg w (fun j => (correction (m j) z (p j) (n j))^2)) +
      avg w (fun j => ∑ i, (u i j-m j)^2) := by
  have av : ∑ i, avg w (u i) = Fintype.card κ * avg w m := by
    rw [sum_avg]
    simp_rw [mean,Law.avg_mul]
  have spread : ∑ i, (avg w (u i)-avg w m)^2 ≤
      avg w (fun j => ∑ i, (u i j-m j)^2) := by
    rw [← sum_avg w (fun i j => (u i j-m j)^2)]
    apply sum_le_sum
    intro i _
    rw [← Law.avg_sub]
    exact square_avg mass pos _
  have split : ∑ i, (avg w (u i)-avg w m)^2 =
      ∑ i, (avg w (u i))^2 - Fintype.card κ * (avg w m)^2 := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, av,
      sum_const,card_univ,nsmul_eq_mul]
    ring
  rw [split] at spread
  linarith only [spread,mul_le_mul_of_nonneg_left (corrected mass pos m p n hp hn z)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card κ))]


theorem grouped (mass : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i)
    (u v : κ → ι → ℝ) (m p n : ι → ℝ)
    (mean : ∀ j, ∑ i, u i j = Fintype.card κ * m j)
    (hp : avg w p ≤ 0) (hn : avg w n ≤ 0) (z η : ℝ)
    (q : Quadratic) (hq : 0 ≤ q.h) (pay : κ → ℝ)
    (bound : ∀ i, q.eval (avg w (u i)) - q.h * η * avg w (v i) ≤ pay i) :
    avg w (fun j => Fintype.card κ * (q.c+q.h*z^2) +
      (q.b-2*q.h*z) * (∑ i, u i j) - q.h *
        (Fintype.card κ * (correction (m j) z (p j) (n j))^2 +
         (∑ i, (u i j-m j)^2) + η * ∑ i, v i j)) ≤ ∑ i, pay i := by
  have sq := group_square mass pos u m p n mean hp hn z
  have l := sum_le_sum (s := univ) (fun i _ => bound i)
  simp only [Quadratic.eval,Q,sum_sub_distrib,sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul,← mul_sum] at l
  have h : ∑ i, avg w (u i) = Fintype.card κ * avg w m := by
    rw [sum_avg]
    simp_rw [mean,Law.avg_mul]
  rw [h,sum_avg w v] at l
  have add (f g : ι → ℝ) : avg w (fun j => f j + g j) = avg w f + avg w g := by
    simp only [avg,mul_add,sum_add_distrib]
  have const (c : ℝ) : avg w (fun _ => c) = c := by simp [avg,← sum_mul,mass]
  simp_rw [mean,Law.avg_sub,Law.avg_mul,add,Law.avg_mul,const]
  linarith only [mul_le_mul_of_nonneg_left sq hq,l]

end
end RadiusChord
#print axioms RadiusChord.grouped
