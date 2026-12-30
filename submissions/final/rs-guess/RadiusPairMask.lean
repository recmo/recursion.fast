import RadiusPairProtocol

namespace RadiusHistory.AuxDebit.PairCheck.Mask
open Finset RadiusShorten
noncomputable section

def normal (o : ℝ) (t : ℕ) := (1+o)^t-1-t*o

theorem normalization (o : ℝ) (t : ℕ) :
    ∑ i ∈ range t, (i:ℝ)*(o^2*(1+o)^(t-(i+1))) = normal o t := by
  induction t with
  | zero => simp [normal]
  | succ t ih =>
    rw [sum_range_succ]
    have shift : (∑ i ∈ range t, (i:ℝ)*(o^2*(1+o)^(t+1-(i+1)))) =
        normal o t * (1+o) := by
      rw [← ih,sum_mul]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show t+1-(i+1) = t-(i+1)+1 by omega,pow_succ]
      ring
    rw [shift,Nat.sub_self,pow_zero,normal,normal,Nat.cast_succ,pow_succ]
    ring

variable (q o : ℝ) (t : ℕ)
def weight (q o : ℝ) (t i : ℕ) := q/normal o t * (o^2*(1+o)^(t-(i+1)))
def suffix (o : ℝ) (t i : ℕ) := -((t-i:ℕ):ℝ)*bits (1+o)

theorem mass (hz : 0 < normal o t) :
    emptyMass (fun i : Fin t => weight q o t i.val) = 1-q := by
  unfold emptyMass
  rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)*weight q o t i)]
  simp only [weight,mul_left_comm _ (q/normal o t),← mul_sum,normalization,
    div_mul_cancel₀ _ hz.ne']

theorem step {i : ℕ} (hi : i < t) :
    suffix o t i = suffix o t (i+1) - bits (1+o) := by
  rw [suffix,suffix,show t-i = t-(i+1)+1 by omega,Nat.cast_add,Nat.cast_one]
  ring

theorem pair (hq : 0 < q) (cap : q < 1) (ho : 0 < o) (hz : 0 < normal o t) (i : ℕ) :
    bits (weight q o t i / (1-q)) + suffix o t (i+1) =
      bits (q*o^2/((1-q)*normal o t)) := by
  have he := sub_pos.mpr cap
  rw [weight,suffix,bits_div (by positivity) he,bits_mul (by positivity) (by positivity),
    bits_div hq hz,bits_mul (by positivity) (by positivity),bits_pow (1+o),
    bits_div (by positivity) (by positivity),bits_mul hq (by positivity),bits_mul he hz]
  ring

end
end RadiusHistory.AuxDebit.PairCheck.Mask
#print axioms RadiusHistory.AuxDebit.PairCheck.Mask.mass
