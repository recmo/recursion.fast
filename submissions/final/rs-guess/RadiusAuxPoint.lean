import RadiusAuxTotals
import RadiusAuxFloor

namespace RadiusHistory.AuxDebit.Floor
noncomputable section

variable {M z n : ℕ}

def prev (M z n : ℕ) := lower M z (n-1)
def curr (M z n : ℕ) := Nat.div (Nat.mul (prev M z n) (Nat.sub M z)) M

theorem next (hm : 0 < M) (hz : z ≤ M) (hn : 1 ≤ n) (size : n < 32768) :
    Bound M (power n ((z:ℝ)/M)) n (curr M z n) := by
  by_cases h : n=1
  · have eq : curr M z 1 = M-z := by
      change M*(M-z)/M=M-z
      exact Nat.mul_div_cancel_left _ hm
    rw [h,eq,power,pow_one]
    exact base hm hz
  have hp := correct hm hz 14 (n-1) (by omega) (by norm_num; omega)
  have he : prev M z n = calcPow M z 14 (n-1) := by
    simp only [prev,lower,Nat.beq_eq,ite_eq_right (by omega : n-1 ≠ 0)]
  have g := product hm hp (base hm hz)
  unfold power at *
  rw [← pow_succ,Nat.sub_add_cancel hn] at g
  rw [curr,he]
  exact g

theorem down {a b : ℕ} (_h : 0 < b) : (↑(a/b:ℕ):ℝ)*b ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a b

def ceilDiv (a b : ℕ) := (a+b-1)/b

theorem up {a b : ℕ} (h : 0 < b) : (a:ℝ) ≤ (ceilDiv a b:ℝ)*b := by
  have hh := Nat.lt_mul_div_succ (a+b-1) h
  rw [Nat.mul_succ,Nat.mul_comm b] at hh
  have le : a ≤ ceilDiv a b*b := by unfold ceilDiv; omega
  exact_mod_cast le

def upper (M a i : ℕ) := min M (a+i)
def lowSum (M z n : ℕ) := (M-upper M (curr M z n) n)*M/z
def highSum (M z n : ℕ) := ceilDiv ((M-curr M z n)*M) z

theorem sums (hm : 0 < M) (hz : z ≤ M) (pos : 0 < z)
    (hn : 1 ≤ n) (size : n < 32768) :
    (lowSum M z n:ℝ) ≤ M*geom n ((z:ℝ)/M) ∧
    M*geom n ((z:ℝ)/M) ≤ (highSum M z n:ℝ) := by
  have pm : 0 < (M:ℝ) := by exact_mod_cast hm
  have pz : 0 < (z:ℝ) := by exact_mod_cast pos
  have h := next hm hz hn size
  have hi : M*power n ((z:ℝ)/M) ≤ (upper M (curr M z n) n:ℝ) := by
    rw [upper,Nat.cast_min,Nat.cast_add]
    exact le_min (mul_le_of_le_one_right pm.le h.cap) (by linarith only [h.hi])
  have le : curr M z n ≤ M := by
    exact_mod_cast h.lo.trans (mul_le_of_le_one_right pm.le h.cap)
  have eq := geom_eq n ((z:ℝ)/M)
  field_simp at eq
  constructor
  · apply le_of_mul_le_mul_right _ pz
    have d := down (a := (M-upper M (curr M z n) n)*M) pos
    rw [Nat.cast_mul,Nat.cast_sub (show upper M (curr M z n) n ≤ M from min_le_left _ _)] at d
    unfold lowSum
    nlinarith only [d,mul_le_mul_of_nonneg_right hi pm.le,congrArg (fun x => x*(M:ℝ)) eq]
  · apply le_of_mul_le_mul_right _ pz
    have u := up (a := (M-curr M z n)*M) pos
    rw [Nat.cast_mul,Nat.cast_sub le] at u
    unfold highSum
    nlinarith only [u,mul_le_mul_of_nonneg_right h.lo pm.le,congrArg (fun x => x*(M:ℝ)) eq]

/-- For trial length n+2 the previous tail uses the already computed
power of exponent n. No second power is needed. -/
theorem previous_hit (hm : 0 < M) (hz : z ≤ M) (size : n < 32768) :
    M * hit n ((z:ℝ)/M) ≤
      (M:ℝ) - (↑(lower M z n * (M+n*z) / M : ℕ) : ℝ) := by
  have pm : 0 < (M:ℝ) := by exact_mod_cast hm
  have p := (enclosure hm hz size).1
  have d := down (a := lower M z n * (M+n*z)) hm
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul] at d
  have e : (M:ℝ) * hit n ((z:ℝ)/M) =
      M - (M+n*(z:ℝ))*power n ((z:ℝ)/M) := by
    unfold hit
    field_simp
  rw [e]
  apply sub_le_sub_left
  apply le_of_mul_le_mul_right _ pm
  nlinarith only [d,mul_le_mul_of_nonneg_right p (show (0:ℝ) ≤ M+n*(z:ℝ) by positivity)]

end
end RadiusHistory.AuxDebit.Floor

#print axioms RadiusHistory.AuxDebit.Floor.previous_hit
