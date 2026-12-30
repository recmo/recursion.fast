import RadiusPairPoint

namespace RadiusHistory.AuxDebit.PairCheck
noncomputable section

variable (C : Cell) (n l h : ℕ)

theorem columns (hl : C.l = coord l) (hh : C.h = coord h)
    (lh : l ≤ h) (hm : h ≤ M) :
    let a := column l h (n+2) false
    let b := column l h (n+2) true
    (M:ℝ)^3*C.A (n+1) ≤ (a.hp:ℝ)-a.hn ∧
    (M:ℝ)^3*C.B (n+1) ≤ (b.hp:ℝ)-b.hn ∧
    (M:ℝ)^3*C.upperMarks (n+1) ≤ (a.mp:ℝ)-a.mn ∧
    (M:ℝ)^3*C.lowerMarks (n+1) ≤ (b.mp:ℝ)-b.mn := by
  let a := point (n+2) l
  let b := point (n+2) h
  let k := (n+1)*(h-l)
  let r := n*(h-l)
  let U := k*a.upper+b.big-a.p
  let V := a.p-(b.big+k*b.upper)
  have pm := pos
  have el : (l:ℝ) = M*C.l := by rw [hl,coord,mul_div_cancel₀ _ pm.ne']
  have eh : (h:ℝ) = M*C.h := by rw [hh,coord,mul_div_cancel₀ _ pm.ne']
  have ek : (k:ℝ) = (n+1:ℝ)*M*C.delta := by
    rw [Nat.cast_mul,Nat.cast_sub lh,Nat.cast_add,Nat.cast_one,el,eh,Cell.delta]
    ring
  have er : (r:ℝ) = (n:ℝ)*M*C.delta := by
    rw [Nat.cast_mul,Nat.cast_sub lh,el,eh,Cell.delta]
    ring
  have L := enclose n l (lh.trans hm)
  have H := enclose n h hm
  have dl : (a.p:ℝ)-b.big ≤ (M:ℝ)^2*C.diff (n+1) := by
    rw [Cell.diff,hl,hh,mul_sub]
    exact sub_le_sub L.low H.high
  have dh : (M:ℝ)^2*C.diff (n+1) ≤ (a.big:ℝ)-b.p := by
    rw [Cell.diff,hl,hh,mul_sub]
    exact sub_le_sub L.high H.low
  have lu : (M:ℝ)^2*C.price C.l (n+1) ≤ U := by
    have t : (M:ℝ)*power n C.l ≤ a.upper := by rw [hl]; exact L.priorPow
    have e := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg k)
    apply upper_from
    rw [Nat.cast_add,Nat.cast_mul,(C.prices n).1,ek]
    rw [ek] at e
    linarith only [e,dl]
  have hv : (V:ℝ) ≤ (M:ℝ)^2*C.price C.h (n+1) := by
    have t : (M:ℝ)*power n C.h ≤ b.upper := by rw [hh]; exact H.priorPow
    have e := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg k)
    apply clipped (mul_nonneg (sq_nonneg _) (C.price_nn C.right _))
    rw [Nat.cast_add,Nat.cast_mul,(C.prices n).2,ek]
    rw [ek] at e
    linarith only [e,dl]
  change (M:ℝ)^3*C.A (n+1) ≤ ↑(k*a.big:ℕ)-↑(k*b.p+(M+(n+1)*l)*V:ℕ) ∧
    (M:ℝ)^3*C.B (n+1) ≤ ↑((M+(n+1)*h)*U+k*b.big:ℕ)-↑(k*a.p:ℕ) ∧
    (M:ℝ)^3*C.upperMarks (n+1) ≤ ↑((2*M+n*h)*U+r*b.big:ℕ)-↑(r*a.p:ℕ) ∧
    (M:ℝ)^3*C.lowerMarks (n+1) ≤ ↑(r*a.big:ℕ)-↑(r*b.p+(2*M+n*l)*V:ℕ)
  have ka := mul_le_mul_of_nonneg_left dh (Nat.cast_nonneg k)
  have kb := mul_le_mul_of_nonneg_left dl (Nat.cast_nonneg k)
  have ra := mul_le_mul_of_nonneg_left dl (Nat.cast_nonneg r)
  have rb := mul_le_mul_of_nonneg_left dh (Nat.cast_nonneg r)
  have av := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (M+(n+1)*l))
  have bu := mul_le_mul_of_nonneg_left lu (Nat.cast_nonneg (M+(n+1)*h))
  have mu := mul_le_mul_of_nonneg_left lu (Nat.cast_nonneg (2*M+n*h))
  have mv := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (2*M+n*l))
  simp only [Cell.A,Cell.B,Cell.upperMarks,Cell.lowerMarks,Nat.cast_add,Nat.cast_mul,
    Nat.cast_one,Nat.cast_ofNat,el,eh,ek,er] at ka kb ra rb av bu mu mv ⊢
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [ka,av]
  · linarith only [kb,bu]
  · linarith only [ra,mu]
  · linarith only [rb,mv]

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.columns
