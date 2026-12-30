import RadiusAuxAffine
import RadiusSite

namespace RadiusHistory.AuxDebit.Cell
open Finset RadiusChord
noncomputable section

structure Dual where
  p : ℝ
  y : ℝ
  h : ℝ
  l : ℝ
  p0 : 0 ≤ p
  h0 : 0 ≤ h
  l0 : 0 ≤ l

variable (C : Cell) (v : Dual) (ρ a : ℝ) (c b : ℕ)

def atEnd (x : ℝ) :=
  v.p*(4*ρ*(C.l+C.h-x)/(C.l+C.h)^2-1) + v.y*(x-a)
    + v.h*(hit (c-1) x-C.subHit (c-1)-a) + v.l*(a-(hit (b-1) x+C.addHit (b-1)))

def atSite (x : ℝ) :=
  v.p*(ρ/x-1) + v.y*(x-a) + v.h*(hit (c-1) x-a) + v.l*(a-hit (b-1) x)

theorem dual_le (pl : 0 < C.l) (pos : 0 ≤ ρ) :
    mix C.θ (C.atEnd v ρ a c b C.l) (C.atEnd v ρ a c b C.h) ≤ atSite v ρ a c b C.y := by
  have t := mul_le_mul_of_nonneg_left
    (Site.tangent pl (C.left.trans C.order) (pl.trans_le C.inside.1) pos) v.p0
  have early := mul_le_mul_of_nonneg_left (C.low_chord (C.tail (c-1)).1) v.h0
  have late := mul_le_mul_of_nonneg_left (C.high_chord (C.tail (b-1)).2) v.l0
  unfold atEnd atSite y mix at *
  simp only [div_eq_mul_inv] at t ⊢
  linarith only [t,early,late]

variable {ι : Type} (I : Finset ι) (q : ι → Trial) (δ e s d : ℝ)

/-- The last crossing can be excluded by the dual alone. -/
theorem positive (pl : 0 < C.l) (pos : 0 ≤ ρ) (bracket : c < b ∨ I = ∅)
    (ok : ∀ i ∈ I, (q i).Valid c b) (hs : 0 ≤ s)
    (ends : ∀ x, x = C.l ∨ x = C.h →
      0 < C.atEnd v ρ a c b x + C.endpointScore I q a δ e s d c b x) :
    0 < atSite v ρ a c b C.y + actualScore I q a δ e s d c b C.y := by
  have trials : mix C.θ (C.endpointScore I q a δ e s d c b C.l)
      (C.endpointScore I q a δ e s d c b C.h) ≤ actualScore I q a δ e s d c b C.y := by
    rcases bracket with lt|rfl
    · exact C.interpolate I q a δ e s d c b lt ok hs
    · simp [mix,endpointScore,actualScore,columns]
  apply lt_of_lt_of_le _ (add_le_add (C.dual_le v ρ a c b pl pos) trials)
  have L := ends C.l (.inl rfl)
  have H := ends C.h (.inr rfl)
  unfold mix
  rcases C.low.eq_or_lt with h|h
  · rw [← h]
    simpa using L
  · linarith only [mul_nonneg (sub_nonneg.mpr C.high) L.le,mul_pos h H]

end
end RadiusHistory.AuxDebit.Cell
#print axioms RadiusHistory.AuxDebit.Cell.positive
