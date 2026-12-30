import RadiusGroupInterval

namespace RadiusCollect
open RadiusHistory RadiusChord Finset
noncomputable section

variable {κ : Type} [Fintype κ] {t : ℝ}

theorem correction_sq (ht : 0 ≤ t) (ht' : t ≤ 1) {m z p n a b : ℝ}
    (na : 0 ≤ a) (nb : 0 ≤ b)
    (plus : m-z-p ≤ mix t a b) (minus : z-m-n ≤ mix t a b) :
    correction m z p n ^ 2 ≤ mix t (a^2) (b^2) := by
  have pos : 0 ≤ mix t a b :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht') na) (mul_nonneg ht nb)
  exact (pow_le_pow_left₀ (le_max_left _ _) (max_le pos (max_le plus minus)) 2).trans
    (blend_sq ht ht' a b)

theorem mean_bounds (ht : 0 ≤ t) (ht' : t ≤ 1)
    (u a b : κ → ℝ) (eq : ∀ i, u i = mix t (a i) (b i))
    {l r : ℝ} (ha : ∑ i, a i ≤ l) (hb : ∑ i, b i ≤ r) :
    (∑ i, u i)/Fintype.card κ ≤ mix t (l/Fintype.card κ) (r/Fintype.card κ) := by
  simp only [eq,mix,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]
  exact blend_mono ht ht' (div_le_div_of_nonneg_right ha (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right hb (Nat.cast_nonneg _))

theorem variance_bound (ht : 0 ≤ t) (ht' : t ≤ 1)
    (u a b : κ → ℝ) (eq : ∀ i, u i = mix t (a i) (b i))
    {v w h k eta price : ℝ} (he : 0 ≤ eta)
    (ha : scatter a ≤ v) (hb : scatter b ≤ w)
    (history : ∑ i, price * spread (u i) ≤ mix t h k) :
    variance u eta price ≤ mix t (v+eta*h) (w+eta*k) := by
  have bound : scatter u ≤ mix t v w := by
    rw [funext eq]
    exact (scatter_mix ht ht' a b).trans (blend_mono ht ht' ha hb)
  refine (add_le_add bound (mul_le_mul_of_nonneg_left history he)).trans ?_
  unfold mix
  exact le_of_eq (by ring)

theorem terms_bound (c : Terms)
    {T V R l r v w a b : ℝ} (hs : c.spread ≤ 0) (hq : c.square ≤ 0)
    (linear : mix t (c.linear*l) (c.linear*r) ≤ c.linear*T)
    (scatterBound : V ≤ mix t v w) (residual : R ≤ mix t a b) :
    mix t (c.real l v a) (c.real r w b) ≤ c.real T V R := by
  have s := mul_le_mul_of_nonpos_left scatterBound (show (c.spread:ℝ) ≤ 0 by exact_mod_cast hs)
  have q := mul_le_mul_of_nonpos_left residual (show (c.square:ℝ) ≤ 0 by exact_mod_cast hq)
  unfold Terms.real mix at *
  linarith only [s,q,linear]

end
end RadiusCollect
#print axioms RadiusCollect.terms_bound
