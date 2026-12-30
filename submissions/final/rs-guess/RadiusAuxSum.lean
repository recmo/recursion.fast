import RadiusAuxCoeffs

namespace RadiusHistory.AuxDebit.Floor
open Finset
noncomputable section

variable {ι : Type} (I : Finset ι) (q : ι → Offer) (v : Prices)
    (k m c b δ d e s : ℕ)

def terms (p f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ I, ((S:ℤ)*(q i).R*p (q i).t + (q i).rate*f (q i).t)

theorem terms_eq (p f : ℕ → ℤ) :
    (terms I q p f:ℝ) = (S:ℝ)*M*∑ i ∈ I,
      ((q i).real.R*value (p (q i).real.t) + (q i).real.rate*value (f (q i).real.t)) := by
  rw [terms,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  have h := mp
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,Offer.rate_eq]
  simp only [Int.cast_natCast,Offer.real,value]
  field_simp

def score (support : ℤ) (z : ℕ) (H B D E : ℤ) (p f : ℕ → ℤ) : ℤ :=
  cash I q v k m c δ d - total I q*c*e +
    ((S:ℤ)^2*v.p)*support + ((S:ℤ)^2*v.y)*z +
    (total I q*c*s + (S:ℤ)^2*v.h)*H -
    ((∑ i ∈ I, (q i).upper c b) + (S:ℤ)^2*v.l)*B +
    dc I q c s*D + (∑ i ∈ I, (q i).right c)*E + terms I q p f

def intercept (e : ℕ) : ℝ := e / ((S:ℝ)*M)
def slopeReal (s : ℕ) : ℝ := s / (S:ℝ)

theorem score_bound_int (hm : 0 < m) (support : ℤ) (z : ℕ)
    (H B D E : ℤ) (p f : ℕ → ℤ) (r : ℝ) (hr : (support:ℝ) ≤ M*r) :
    (score I q v k m c b δ d e s support z H B D E p f:ℝ) ≤ (S:ℝ)*M*
      (v.real.p*r + v.real.y*(x z-k/(m:ℝ)) + v.real.h*(value H-k/(m:ℝ)) +
        v.real.l*(k/(m:ℝ)-value B) +
        columns I (fun i => (q i).real) (k/(m:ℝ)) (x δ) (intercept e) (slopeReal s)
          (x d) c b (value H) (value B) (value D) (value E)
          (fun t => value (p t)) (fun t => value (f t))) := by
  have ps := sp
  have pm := mp
  have hj : (total I q:ℝ) = ∑ i ∈ I, (q i).real.J := by
    simp [total,Offer.real]
  have h := cash_bound I q v k m c δ d hm
  have g := mul_le_mul_of_nonneg_left hr (show 0 ≤ (S:ℝ)^2*v.p by positivity)
  simp only [score,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,
    Int.cast_natCast,Int.cast_sum,Offer.upper_eq,Offer.right_eq,terms_eq,dc_eq,hj,← mul_sum]
  apply le_trans (add_le_add (add_le_add (add_le_add (sub_le_sub
    (add_le_add (add_le_add (add_le_add (sub_le_sub h le_rfl) g) le_rfl) le_rfl) le_rfl)
    le_rfl) le_rfl) le_rfl)
  unfold columns
  simp only [Prices.real,value,x,intercept,slopeReal]
  apply le_of_eq
  field_simp
  ring

end
end RadiusHistory.AuxDebit.Floor
#print axioms RadiusHistory.AuxDebit.Floor.score_bound_int
