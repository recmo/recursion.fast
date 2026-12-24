import PackedTower

namespace Packed674
open LeanVM.Parameters Lvm6.Ring
noncomputable section

def coord {F : Type} [Field F] (s : F ≃+* F) (z : F) := (s z + 1)⁻¹
def factor {F : Type} [Field F] (s : F ≃+* F) (z : F) := (s z + 1) * (z + s z)⁻¹

theorem normalized {F : Type} [Field F] [CharP F 2] (s : F ≃+* F) (z : F) (h : z ≠ s z) :
    low s z = factor s z * (1 + coord s z) ∧ high s z = factor s z * coord s z := by
  have hn : s z + 1 ≠ 0 := by
    intro he
    have he' : s z = 1 := by simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left he
    exact h ((s.injective (he'.trans (map_one s).symm)).trans he'.symm)
  have hc : (s z + 1) * (s z + 1)⁻¹ = 1 := mul_inv_cancel₀ hn
  simp only [low, high, factor, coord, div_eq_mul_inv, sub_eq_add_neg, CharTwo.neg_eq]
  constructor
  · rw [mul_add, mul_one, mul_right_comm (s z + 1), hc, one_mul, ← add_one_mul,
        add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · rw [mul_right_comm (s z + 1), hc]

theorem tensor {F : Type} [Field F] [CharP F 2] (s t : F ≃+* F)
    (z y : F) (nz : z ≠ s z) (ny : y ≠ t y) (i : Fin 4) :
    let a := coord s z
    let b := coord t y
    ![low s z * low t y, high s z * low t y, low s z * high t y, high s z * high t y] i =
      (factor s z * factor t y) * ![(1+a)*(1+b), a*(1+b), (1+a)*b, a*b] i := by
  have hz := normalized s z nz
  have hy := normalized t y ny
  simp only [hz.1,hz.2,hy.1,hy.2]
  fin_cases i <;> exact mul_mul_mul_comm _ _ _ _

end
end Packed674
