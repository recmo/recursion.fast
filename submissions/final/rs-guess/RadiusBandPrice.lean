import RadiusBand
import RadiusTiltScore

namespace RadiusHistory.Band
open Real TiltFloor

def raw (a b : ℕ) := RadiusLog.lower (2^64*a) b (2^60) 24

theorem raw_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (bias : b ≤ 2^64*a) :
    ((raw a b:ℝ)-64*2^24)/2^24 ≤ price a b := by
  have pow : (2:ℝ)^raw a b * (b:ℝ)^(2^24:ℕ) ≤ (2^64*(a:ℝ))^(2^24:ℕ) := by
    have h := RadiusLog.lower_spec hb bias (by decide : 0 < 2^60) 24
    simpa only [raw,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr h
  have h := Real.log_le_log (by positivity) pow
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow] at h
  push_cast at h
  unfold price
  rw [div_le_div_iff₀ (by norm_num) log2pos]
  linarith only [h]

def scaled (z : ℕ) : ℤ := ((P:ℤ)*((z:ℤ)-64*2^24))/2^24
def down (a b : ℕ) := scaled (raw a b)

theorem floor (z : ℕ) : score (scaled z) ≤ ((z:ℝ)-64*2^24)/2^24 := by
  have e : (scaled z:ℤ)*2^24 ≤ (P:ℤ)*((z:ℤ)-64*2^24) :=
    Int.ediv_mul_le _ (by decide)
  have f : (scaled z:ℝ)*2^24 ≤ (P:ℝ)*((z:ℝ)-64*2^24) := by exact_mod_cast e
  unfold score
  rw [div_le_div_iff₀ sp (by norm_num),mul_comm _ (P:ℝ)]
  exact f

theorem down_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (bias : b ≤ 2^64*a) :
    score (down a b) ≤ price a b :=
  (floor (raw a b)).trans (raw_bound ha hb bias)

theorem up_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (bias : a ≤ 2^64*b) :
    price a b ≤ score (-down b a) := by
  have h := neg_le_neg (down_bound hb ha bias)
  unfold price score at *
  rw [Int.cast_neg,neg_div]
  rw [← neg_div,neg_sub] at h
  exact h

end RadiusHistory.Band
#print axioms RadiusHistory.Band.down_bound
