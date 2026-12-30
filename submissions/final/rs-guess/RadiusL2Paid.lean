import RadiusL2Credit

namespace RadiusL2.Plain
open Finset Module RadiusShorten Polynomial
open scoped Classical
noncomputable section

variable {ι : Type} {R : Rates} {s : Step ι} {E H : Finset ι}
    {tail here : ℝ}

set_option maxRecDepth 4096 in
theorem paid (price : Credit R.p.k 590 s.beta) (size : H.card ≤ 590)
    (ht : 0 ≤ tail) (hh : 0 ≤ here) (score : affordable R s E H tail here) :
    128*here ≤ (H.card.choose (min R.p.k H.card):ℝ) *
      mask ((s.r:ℝ)/s.d) (min R.p.k H.card) E.card *
      chargeFactor R.p.k H.card s.fresh.length R.rho R.factor tail := by
  have hr := zero_le_one.trans R.one
  have hf := R.factor_pos
  have hc : 0 ≤ chargeFactor R.p.k H.card s.fresh.length R.rho R.factor tail := by
    unfold chargeFactor
    positivity
  have hm : 0 ≤ mask ((s.r:ℝ)/s.d) (min R.p.k H.card) E.card := by
    unfold mask
    positivity
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : U ≠ 0)).mp
  conv_rhs => rw [mul_assoc,mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right (price.price size) (by positivity))
  apply le_trans _ score
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

variable {F V A : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup A] [Module F A]

set_option maxRecDepth 4096 in
theorem step_bound {old : ι → A →ₗ[F] degreeLT F R.p.k} {lift : Dual F V → A}
    {a : Fin R.p.k → V} {b : ι → Fin R.p.k → V} {x : ι → F}
    (m : Marked old lift a b x E H s.fresh)
    (price : Credit R.p.k 590 s.beta) (size : H.card ≤ 590)
    (ht : 0 ≤ tail) (hh : 0 ≤ here) (score : affordable R s E H tail here)
    (next : Space F A R.p.k → (ι → F) → ℝ)
    (nn : ∀ T, 0 ≤ next T x) {scale : ℝ} (pos : 0 ≤ scale)
    (ok : ∀ T : Space F A R.p.k, (∀ φ, liftSlot lift a φ ∈ T) → scale*tail ≤ next T x) :
    scale*(128*here) ≤ stage old R.rho R.factor (law F E s.d s.r) s.fresh next x := by
  let L := min R.p.k H.card
  let o : ℝ := (s.r:ℝ)/s.d
  let pay := fun I => run old R.rho R.factor (initialSites R.p.k I s.fresh)
    (testSites R.p.k I s.fresh) next x
  have h := ordinary_lower (pay:=pay) m.inside L (show 0 ≤ o by unfold o; positivity)
    (fun I => run_pos old (zero_le_one.trans R.one) R.factor_pos.le nn _ _)
    (fun I sub eq => m.ordinary R.one R.factor_pos.le (mul_nonneg pos ht) ok sub
      (by rw [eq]; exact min_eq_right (min_le_left _ _)))
  rw [card_powersetCard] at h
  apply le_trans _ h
  apply le_trans (mul_le_mul_of_nonneg_left (paid price size ht hh score) pos)
  unfold chargeFactor L o
  exact le_of_eq (by ring)

end
end RadiusL2.Plain
#print axioms RadiusL2.Plain.step_bound
