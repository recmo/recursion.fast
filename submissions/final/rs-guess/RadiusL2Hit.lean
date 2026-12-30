import RadiusL2Quote

namespace RadiusL2.Numeric
open RadiusCollect
noncomputable section

def S : ℕ := 10000000000000000

def miss (t r s : ℕ) := s^(t-1)*(s+t*r)
def high (t r s : ℕ) := S - S*miss t r s/(s+r)^t

theorem hit_ratio {t r s : ℕ} (ht : 0 < t) (hs : 0 < s+r) :
    nextHit t ((r:ℝ)/(s+r)) = 1 - (miss t r s:ℝ)/↑((s+r)^t:ℕ) := by
  have hsum : (0:ℝ) < s+r := by exact_mod_cast hs
  cases t with
  | zero => omega
  | succ t =>
    unfold nextHit firstHit miss
    rw [Nat.succ_sub_one,show 1-(r:ℝ)/(s+r) = s/(s+(r:ℝ)) by field_simp; ring]
    push_cast
    rw [pow_succ,div_pow,pow_succ]
    field_simp
    ring

theorem hit_upper {t r s : ℕ} (ht : 0 < t) (hs : 0 < s) :
    nextHit t ((r:ℝ)/(s+r)) ≤ (high t r s:ℝ)/S := by
  have hp : (0:ℝ) < S := by norm_num [S]
  have h : S*(s+r)^t ≤ high t r s*(s+r)^t + S*miss t r s := by
    have e := Nat.div_mul_le_self (S*miss t r s) ((s+r)^t)
    refine le_trans (Nat.mul_le_mul_right ((s+r)^t) (show S ≤ high t r s +
      S*miss t r s/(s+r)^t by unfold high; omega)) ?_
    rw [add_mul]
    exact Nat.add_le_add_left e _
  rw [hit_ratio ht (by omega)]
  have d : (0:ℝ) < ↑((s+r)^t:ℕ) := by positivity
  rw [le_div_iff₀' hp,mul_sub,mul_one,← mul_div_assoc,sub_le_comm,le_div_iff₀ d,
    sub_mul,sub_le_iff_le_add']
  exact_mod_cast h

end
end RadiusL2.Numeric
