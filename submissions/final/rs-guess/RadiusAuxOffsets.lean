import RadiusAuxInputs

namespace RadiusHistory.AuxDebit.Floor
noncomputable section

def ceilPos (z : ℤ) (d : ℕ) := ceilDiv z.toNat d

theorem ceilPos_bound (z : ℤ) {d : ℕ} (hd : 0 < d) :
    max 0 (z:ℝ) / d ≤ (ceilPos z d : ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
  apply le_trans _ (up (a := z.toNat) hd)
  rw [← Int.cast_natCast,Int.toNat_eq_max,Int.cast_max,Int.cast_zero,max_comm]

structure Offsets where
  subHit : ℕ
  addHit : ℕ
  subMarks : ℕ
  addMarks : ℕ
  subPairs : ℕ

def offsets (l h n : ℕ) : Offsets :=
  if n = 0 then ⟨0,0,0,0,0⟩ else
  let f := raw l h n
  let d := (h:ℤ)-l
  let U := d*f.A-M*f.p
  let V := max 0 (M*f.p-d*f.B)
  let R := d*(f.S-f.a)+M*f.P
  let T := max 0 (d*(f.s+f.b)-M*f.P)
  ⟨ceilPos (n*d*f.P*M-((M:ℤ)+n*(l:ℤ))*V) (4*M^2),
   ceilPos (((M:ℤ)+n*(h:ℤ))*U-n*d*f.p*M) (4*M^2),
   ceilPos (((n:ℤ)-1)*U*h-2*T*M) (4*(M*h)),
   ceilPos (2*R*M-((n:ℤ)-1)*V*l) (4*(M*l)),
   ceilPos (R*M-n*V*l) (4*(M*l))⟩

theorem offsets_bound (C : Cell) {l h n : ℕ} (cl : C.l = x l) (ch : C.h = x h)
    (pl : 0 < l) (lh : l ≤ h) (hm : h ≤ M) (size : n < 32768) :
    M*C.subHit n ≤ ((offsets l h n).subHit:ℝ) ∧
    M*C.addHit n ≤ ((offsets l h n).addHit:ℝ) ∧
    M*C.subMarks n ≤ ((offsets l h n).subMarks:ℝ) ∧
    M*C.addMarks n ≤ ((offsets l h n).addMarks:ℝ) ∧
    M*C.subPairs n ≤ ((offsets l h n).subPairs:ℝ) := by
  by_cases hn : n=0
  · simp [hn,offsets,Cell.subHit,Cell.addHit,Cell.subMarks,Cell.addMarks,Cell.subPairs,
      Cell.pad,Cell.price,Cell.sumPrice]
  have low : (M:ℝ)*C.l = l := by rw [cl,x]; exact mul_div_cancel₀ _ mp.ne'
  have high : (M:ℝ)*C.h = h := by rw [ch,x]; exact mul_div_cancel₀ _ mp.ne'
  have diff : (M:ℝ)*C.delta = (h:ℝ)-l := by rw [Cell.delta,mul_sub,low,high]
  have hn1 : 1 ≤ n := by omega
  have b := (inputs C cl ch pl lh hm hn1 size).offsets (by rw [cl]; exact div_pos (by exact_mod_cast pl) mp) mp hn1
  simp only [Cell.Inputs.U,Cell.Inputs.V,Cell.Inputs.R,Cell.Inputs.T,inputs,diff,low,high] at b
  have ph := pl.trans_le lh
  have pm : 0 < M := by decide
  simp only [offsets,ite_eq_right hn]
  refine ⟨b.1.trans ?_,b.2.1.trans ?_,b.2.2.1.trans ?_,b.2.2.2.1.trans ?_,
    b.2.2.2.2.trans ?_⟩ <;>
    (apply le_trans _ (ceilPos_bound _ (by positivity))
     simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_zero,
       Int.cast_one,Int.cast_ofNat,Int.cast_max,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
     exact le_rfl)

end
end RadiusHistory.AuxDebit.Floor
#print axioms RadiusHistory.AuxDebit.Floor.offsets_bound
