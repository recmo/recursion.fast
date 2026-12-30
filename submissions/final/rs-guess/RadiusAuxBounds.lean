import RadiusAuxPoint
import RadiusAuxZero

namespace RadiusHistory.AuxDebit.Floor
noncomputable section

structure Totals where
  lowHit : ℤ
  highHit : ℤ
  lowMarks : ℤ
  highMarks : ℤ
  lowPairs : ℤ

def totals (M z n : ℕ) : Totals :=
  if n = 0 then ⟨0,0,0,0,0⟩ else
  let p := curr M z n
  let P := upper M p n
  let s := lowSum M z n
  let S := highSum M z n
  ⟨(M:ℤ) - ceilDiv ((M+n*z)*P) M,
   (M:ℤ) - (↑((M+n*z)*p/M:ℕ) : ℤ),
   (↑((n+1)*M:ℕ):ℤ) - 2*S + ↑((n-1)*p:ℕ),
   (↑((n+1)*M:ℕ):ℤ) - 2*s + ↑((n-1)*P:ℕ),
   (s:ℤ) - ↑(n*P:ℕ)⟩

structure Encloses (M z n : ℕ) (T : Totals) : Prop where
  hitLo : (T.lowHit:ℝ) ≤ M * hit n ((z:ℝ)/M)
  hitHi : M * hit n ((z:ℝ)/M) ≤ T.highHit
  marksLo : (T.lowMarks:ℝ) ≤ M * marks n ((z:ℝ)/M)
  marksHi : M * marks n ((z:ℝ)/M) ≤ T.highMarks
  pairsLo : (T.lowPairs:ℝ) ≤ M * pairs n ((z:ℝ)/M)

variable {M z n : ℕ}

theorem enclose (hm : 0 < M) (hz : z ≤ M) (pos : 0 < z)
    (size : n < 32768) : Encloses M z n (totals M z n) := by
  by_cases hn : n = 0
  · constructor <;> simp [hn,totals,hit,marks,pairs,power,geom]
  have pm : 0 < (M:ℝ) := by exact_mod_cast hm
  have hn1 : 1 ≤ n := by omega
  have h := next hm hz hn1 size
  have hi : M*power n ((z:ℝ)/M) ≤ (upper M (curr M z n) n:ℝ) := by
    rw [upper,Nat.cast_min,Nat.cast_add]
    exact le_min (mul_le_of_le_one_right pm.le h.cap) (by linarith only [h.hi])
  have g := sums hm hz pos hn1 size
  have f : 0 ≤ (M:ℝ)+n*(z:ℝ) := by positivity
  have e : (M:ℝ) * hit n ((z:ℝ)/M) =
      M - (M+n*(z:ℝ))*power n ((z:ℝ)/M) := by
    unfold hit
    field_simp
  have a : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hn1)
  constructor <;> simp only [totals,ite_eq_right hn,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_mul,
    Int.cast_ofNat,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hn1]
  · have u := up (a := (M+n*z)*upper M (curr M z n) n) hm
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul] at u
    rw [e]
    apply sub_le_sub_left
    apply le_of_mul_le_mul_right _ pm
    nlinarith only [u,mul_le_mul_of_nonneg_left hi f]
  · have d := down (a := (M+n*z)*curr M z n) hm
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul] at d
    rw [e]
    apply sub_le_sub_left
    apply le_of_mul_le_mul_right _ pm
    nlinarith only [d,mul_le_mul_of_nonneg_left h.lo f]
  · unfold marks
    nlinarith only [g.2,mul_le_mul_of_nonneg_left h.lo a]
  · unfold marks
    nlinarith only [g.1,mul_le_mul_of_nonneg_left hi a]
  · unfold pairs
    nlinarith only [g.1,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n)]

end
end RadiusHistory.AuxDebit.Floor
#print axioms RadiusHistory.AuxDebit.Floor.enclose
