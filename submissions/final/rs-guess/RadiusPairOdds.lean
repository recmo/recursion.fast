import RadiusPairDesign

namespace RadiusHistory.AuxDebit.PairCheck.Mask
open RadiusShorten
noncomputable section

def z (d a t : ℕ) := (d+a)^t - d^(t-1)*(d+t*a)
def numerator (u d a t : ℕ) := u*a^2*d^(t-2)

variable {u v d a t : ℕ}

theorem normal_eq (hd : 0 < d) (ht : 2 ≤ t) (hz : 0 < z d a t) :
    normal (a/(d:ℝ)) t = (z d a t:ℝ)/(d:ℝ)^t := by
  have le : d^(t-1)*(d+t*a) ≤ (d+a)^t := (Nat.sub_pos_iff_lt.mp hz).le
  have pd : 0 < (d:ℝ) := by positivity
  rw [normal,z,Nat.cast_sub le,show 1+(a:ℝ)/d = (↑d+↑a)/↑d by field_simp]
  push_cast
  rw [div_pow,sub_div]
  have e : (d:ℝ)^t = (d:ℝ)^(t-1)*d := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [e]
  field_simp
  ring

theorem ratio (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) (ht : 2 ≤ t)
    (hz : 0 < z d a t) :
    let q := u/(↑(u+v:ℕ):ℝ)
    let o := a/(d:ℝ)
    q*o^2/((1-q)*normal o t) = (numerator u d a t:ℝ)/↑(v*z d a t:ℕ) := by
  dsimp only
  rw [normal_eq hd ht hz,numerator]
  push_cast
  have e : (d:ℝ)^t = (d:ℝ)^(t-2)*d^2 := by rw [← pow_add,Nat.sub_add_cancel ht]
  rw [e]
  have pn : (0:ℝ) < u+v := by positivity
  have miss : 1-(u:ℝ)/(u+v) = v/(u+v:ℝ) := by field_simp; ring
  rw [miss]
  field_simp

end
end RadiusHistory.AuxDebit.PairCheck.Mask
#print axioms RadiusHistory.AuxDebit.PairCheck.Mask.ratio
