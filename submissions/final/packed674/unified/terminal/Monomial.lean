import PackedBundle0315

/- Monomial messages for the random-domain terminal opening. The extractor's
   Horner table takes these coefficients directly, in descending order. -/
namespace Packed674.Monomial
open Polynomial Finset LeanVM.Parameters Lvm Lvm.T Lvm.X Lvm6.X Lvm6.Balanced
noncomputable section

def message (n : Nat) (a : Nat → E2) : E2[X] :=
  ∑ i ∈ range n, C (a i) * X^i

theorem message_coeff (n : Nat) (a : Nat → E2) (j : Nat) :
    (message n a).coeff j = if j < n then a j else 0 := by
  simp [message]

def shift (a : Nat → E2) : Nat → E2
  | 0 => 0
  | i+1 => a i

theorem shift_eq (n : Nat) (a : Nat → E2) :
    message (n+1) (shift a) = X * message n a := by
  apply AddMonoidAlgebra.ext
  ext1 j
  cases j with
  | zero => simp [message_coeff, shift]
  | succ j => simp [coeff_X_mul, message_coeff, shift]

theorem fold_eval (n : Nat) (f g : Nat → E2) (a b x : E2) :
    (message n g + C a * message n f + C b * message (n+1) (shift f)).eval x =
      (message n g).eval x + (a + b*x) * (message n f).eval x := by
  rw [shift_eq]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

theorem direct_table (l : Fin 3) (a : Nat → E2) (M : Mem)
    (h : ∀ j < RowFold.terms l, rdE2 M (RowFold.coeffBase + 2*j) =
      a (RowFold.terms l - 1 - j)) :
    RowFold.Table l (message (RowFold.terms l) a) M := by
  have pos : 0 < RowFold.terms l := by fin_cases l <;> decide
  constructor
  · have bound : (message (RowFold.terms l) a).natDegree ≤ RowFold.terms l - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      have := mem_range.mp hi
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
    omega
  · intro j hj
    rw [h j hj, message_coeff, ite_eq_left (by omega)]

end
end Packed674.Monomial
