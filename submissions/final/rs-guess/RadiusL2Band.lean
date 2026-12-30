import RadiusL2Chord

namespace RadiusL2
noncomputable section

def saving (v p l h : ℝ) :=
  (1-pivot)*p*max 0 (v-h)^2 + ratio*(1-p)*max 0 (l-v)^2

def band (v p l h err : ℝ) :=
  (v-ratio)^2 + ratio*v*(1-v) + err + cost*(1-l)^2 - saving v p l h

theorem band_le {v p l z h : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hl : l ≤ z) (hh : z ≤ h) (hz : z ≤ 1) (err : ℝ) :
    saved v p z + ratio*v*(1-v) + err + cost*(1-z)^2 ≤ band v p l h err := by
  have sq {x y : ℝ} (e : x ≤ y) : max 0 x ^ 2 ≤ y^2 := by
    rcases le_total x 0 with f|f
    · rw [max_eq_left f,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    rw [max_eq_right f]
    exact pow_le_pow_left₀ f e 2
  have hot := sq (sub_le_sub (le_refl v) hh)
  have cold := sq (sub_le_sub hl (le_refl v))
  have delta := pow_le_pow_left₀ (sub_nonneg.mpr hz)
    (sub_le_sub (le_refl (1:ℝ)) hl) 2
  unfold saved band saving
  linarith only [
    mul_le_mul_of_nonneg_left hot (mul_nonneg (show 0 ≤ 1-pivot by norm_num [pivot]) hp.1),
    mul_le_mul_of_nonneg_left cold (mul_nonneg (show 0 ≤ ratio by norm_num [ratio])
      (sub_nonneg.mpr hp.2)),
    mul_le_mul_of_nonneg_left delta (show 0 ≤ cost by norm_num [cost])]

def gain (v p l h err d : ℝ) :=
  (v+ratio)/2 - d/4 - band v p l h err / (4*d)

theorem min_gain (x : ℝ) {d : ℝ} (hd : 0 < d) :
    (x+ratio)/2 - d/4 - (x-ratio)^2/(4*d) ≤ min x ratio := by
  apply le_min
  · rw [sub_le_comm, le_div_iff₀ (by positivity)]
    apply sub_nonneg.mp
    convert sq_nonneg (x-ratio+d) using 1
    ring
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  apply sub_nonneg.mp
  convert sq_nonneg (x-ratio-d) using 1
  ring

def base (l err d : ℝ) :=
  ratio/2-d/4-(ratio^2+err+cost*(1-l)^2)/(4*d)
def linear (d : ℝ) := 1/2+ratio/(4*d)
def quad (d : ℝ) := -(1-ratio)/(4*d)

theorem inside (v l h err d : ℝ) :
    gain v 1 l h err d =
    clipped (base l err d) (linear d) (quad d) ((1-pivot)/(4*d)) 1 (-h) v := by
  unfold gain clipped band base linear quad saving
  rw [one_mul,← sub_eq_add_neg]
  ring

theorem outside (v l h err d : ℝ) :
    gain v 0 l h err d =
    clipped (base l err d) (linear d) (quad d) (ratio/(4*d)) (-1) l v := by
  unfold gain clipped band base linear quad saving
  rw [show -1*v+l = l-v by ring]
  ring

theorem band_endpoints {x y v d p : ℝ} (hx : x ≤ v) (hy : v ≤ y)
    (hd : 0 < d) (side : p = 0 ∨ p = 1) (l h err : ℝ) :
    min (gain x p l h err d) (gain y p l h err d) ≤ gain v p l h err d := by
  rcases side with e|e
  · simp only [e,outside]
    apply endpoints hx hy
    · unfold ratio
      positivity
    unfold quad ratio
    field_simp
    norm_num
  simp only [e,inside]
  apply endpoints hx hy
  · exact div_nonneg (by norm_num [pivot]) (by positivity)
  unfold quad pivot ratio
  field_simp
  norm_num

end
end RadiusL2
#print axioms RadiusL2.band_endpoints
