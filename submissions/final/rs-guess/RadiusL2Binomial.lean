import RadiusL2Fraction

namespace RadiusL2.Numeric
open RadiusCollect RadiusShorten Finset
noncomputable section

def atom (t x r : ℕ) :=
  t.descFactorial r / r.factorial * x^r * (D-x)^(t-r-(t-16))

def common (t x : ℕ) := (D-x)^(t-16)

theorem atom_eq {x r : ℕ} (hx : x ≤ D) (t : ℕ) (hr : r ≤ 16) :
    (atom t x r:ℝ)*common t x =
      (tail t r (point x)-tail t (r+1) (point x))*(D:ℝ)^t := by
  rw [tail_mass,atom,← Nat.choose_eq_descFactorial_div_factorial]
  by_cases e : r ≤ t
  · have := dp
    rw [common,← Nat.cast_mul,mul_assoc _ ((D-x)^(t-r-(t-16))),← pow_add,
      Nat.sub_add_cancel (by omega : t-16 ≤ t-r)]
    push_cast [Nat.cast_sub hx]
    unfold point
    rw [show 1-(x:ℝ)/D = ((D:ℝ)-x)/D by field_simp,div_pow,div_pow,
      show (D:ℝ)^t = (D:ℝ)^r*D^(t-r) by rw [← pow_add,Nat.add_sub_of_le e]]
    field_simp
  · simp [Nat.choose_eq_zero_of_lt (by omega : t < r)]

theorem tail_nn (t r : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ tail t r y := by
  induction t generalizing r with
  | zero => rw [tail]; split <;> norm_num
  | succ t ih =>
    rw [tail]
    exact add_nonneg (mul_nonneg hy.1 (ih _)) (mul_nonneg (sub_nonneg.mpr hy.2) (ih _))

def tick (r : ℕ) := lg (r+1) (r-1)

theorem tick_le {r : ℕ} (hr : 2 ≤ r) : scaledLog (tick r) ≤ slope 2 (r+1) := by
  have h := lg_le (by omega : 0 < r-1) (by omega : r-1 ≤ r+1)
  unfold tick slope
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at h
  rw [show (↑(r+1:ℕ):ℝ)-↑(2:ℕ) = r-1 by push_cast; ring]
  exact h

structure Tally where
  mass : ℕ
  weight : ℕ
  debit : ℕ

def tally (t x : ℕ) (n : ℕ) :=
  Nat.rec (motive:=fun _ => Tally) ⟨atom t x 0+atom t x 1,0,0⟩
    (fun j q =>
      let m := q.mass + atom t x (2+j)
      let w := tick (2+j)
      ⟨m,q.weight+w,q.debit+w*m⟩) n

def income (t x r : ℕ) := (tick r:ℝ)*tail t (r+1) (point x)
def cash (t x : ℕ) (q : Tally) := (q.weight:ℝ)*D^t - q.debit*(common t x:ℝ)

theorem tally_eq {x n : ℕ} (hx : x ≤ D) (t : ℕ) (hn : n ≤ 15) :
    let q := tally t x n
    (q.mass:ℝ)*common t x = (1-tail t (2+n) (point x))*(D:ℝ)^t ∧
    cash t x q = (∑ i ∈ Ico 2 (2+n), income t x i)*(D:ℝ)^t := by
  induction n with
  | zero =>
    have a := atom_eq hx t (by decide : 0 ≤ 16)
    have b := atom_eq hx t (by decide : 1 ≤ 16)
    rw [tail_zero] at a
    rw [show tally t x 0 = ⟨atom t x 0+atom t x 1,0,0⟩ by rfl]
    simp only [cash,Nat.cast_add,Nat.cast_zero,zero_mul,sub_zero,add_zero,Ico_self,sum_empty,and_true]
    linarith only [a,b]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have c := atom_eq hx t (by omega : 2+n ≤ 16)
    rw [← Nat.add_assoc 2 n 1,sum_Ico_succ_top (by omega : 2 ≤ 2+n)]
    have m : (↑((tally t x n).mass + atom t x (2+n):ℕ):ℝ)*common t x =
        (1-tail t (2+n+1) (point x))*(D:ℝ)^t := by
      rw [Nat.cast_add]; linarith only [a,c]
    refine ⟨m,?_⟩
    change cash t x ⟨_,(tally t x n).weight+tick (2+n),
      (tally t x n).debit+tick (2+n)*((tally t x n).mass+atom t x (2+n))⟩ = _
    simp only [cash,Nat.cast_add,Nat.cast_mul,income] at b m ⊢
    linarith only [b,congrArg (fun z => (tick (2+n):ℝ)*z) m]

end
end RadiusL2.Numeric
