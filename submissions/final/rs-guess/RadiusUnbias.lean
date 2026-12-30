/- Append after RadiusCredit.lean. Cancel the fixed bias before using the
shortening bound as a comparison of sampling masses. -/
namespace RadiusShorten

def Shift (a b : Fraction) (e : Nat) := a.num = b.num*2^e ∧ a.den = b.den

theorem same (a : Fraction) : Shift a a 0 :=
  ⟨by rw [Nat.pow_zero,Nat.mul_one],rfl⟩

theorem bias (a b : Nat) : Shift (biased a b) ⟨a,b⟩ 64 :=
  ⟨Nat.shiftLeft_eq _ _,rfl⟩

theorem Shift.mul {a b c d : Fraction} {m n : Nat} (h : Shift a b m) (g : Shift c d n) :
    Shift (times a c) (times b d) (m+n) := by
  simp only [Shift,times,h.1,g.1,h.2,g.2,Nat.pow_add]
  exact ⟨by ac_rfl,trivial⟩

theorem Shift.pow {a b : Fraction} {m : Nat} (h : Shift a b m) (n : Nat) :
    Shift (power a n) (power b n) (m*n) := by
  simp only [Shift,power,h.1,h.2,Nat.mul_pow,Nat.pow_mul]
  exact ⟨trivial,trivial⟩

def exactMix (k t : Nat) (row : Aux) (oddsInv : Fraction) (x : Nat) :=
  let j := row.j
  let h := k*U-t*j
  let left := adjusted k k ⟨k*U,h⟩ x
  let right := times (times (choose k (k-j) x) (power oddsInv j))
    (power ⟨(k-j)*U,h⟩ (k-j))
  times (power left (U-t)) (power right t)

theorem mix_shift {k t : Nat} {row : Aux} (ht : t ≤ U) (hj : row.j ≤ k) (d r x : Nat) :
    Shift (mix k t row (biased d r) x) (exactMix k t row ⟨d,r⟩ x) (64*U*k) := by
  let h := k*U-t*row.j
  have l := (same (choose k k x)).mul ((bias (k*U) h).pow k)
  have w := ((same (choose k (k-row.j) x)).mul ((bias d r).pow row.j)).mul
    ((bias ((k-row.j)*U) h).pow (k-row.j))
  have s := (l.pow (U-t)).mul (w.pow t)
  rw [Nat.zero_add,Nat.zero_add,← Nat.mul_add,Nat.add_sub_of_le hj,
      ← Nat.mul_add,Nat.sub_add_cancel ht,Nat.mul_right_comm] at s
  exact s

def ExactCredit (p : Params) (t loss beta d r x : Nat) :=
  Pass (plain p.k loss beta x) ∨
  ∃ row ∈ p.rows, 0 < row.j ∧ row.j < p.k ∧ row.gap ≤ x ∧
    Pass (pricedLine (exactMix p.k t row ⟨d,r⟩ x) (loss*U)
      ((U-t)*555+t*row.bits) beta x)

theorem unbias {p : Params} {t loss beta d r x : Nat}
    (ht : t ≤ U) (ok : Credit p t loss beta (biased d r) x) :
    ExactCredit p t loss beta d r x := by
  rcases ok with plainOk | ⟨row,mem,small,hj,gap,cert⟩
  · exact .inl plainOk
  refine .inr ⟨row,mem,small,hj,gap,?_⟩
  have s := mix_shift ht (Nat.le_of_lt hj) d r x
  simp only [Pass,shortened,pricedLine,times,charge,s.1,s.2,Nat.mul_one] at cert ⊢
  rw [Nat.pow_add 2 (_+_) (64*U*p.k), ← Nat.mul_assoc,
      Nat.mul_right_comm _ (2^(64*U*p.k)), Nat.mul_right_comm _ (2^(64*U*p.k))] at cert
  exact Nat.le_of_mul_le_mul_right cert (Nat.two_pow_pos _)

end RadiusShorten
