import RadiusAlign
import RadiusBinaryBlocks

namespace RadiusAlign
open Finset RadiusBinaryBlocks

def columns (x : ℕ → Digits) : Digits :=
  ⟨column (fun i => (x i).miss), column (fun i => (x i).one)⟩

def multiply (x y : Digits) : Digits :=
  ⟨align (x.miss*y.miss), align (x.miss*y.one+x.one*y.miss)⟩

theorem packed_product (x y : ℕ → Digits)
    (hx : ∀ i ∈ lanes, (x i).miss + (x i).one ≤ 2^72)
    (hy : ∀ i ∈ lanes, (y i).miss + (y i).one ≤ (6250*6249/2)*2^72) :
    multiply (columns x) (columns y) =
      columns (fun i => (x i).product (y i) (2^72)) := by
  have bound (i : ℕ) (hi : i ∈ lanes) (j : ℕ) (hj : j ∈ lanes) :
      ((x i).miss + (x i).one)*((y j).miss + (y j).one) < 2^170 :=
    lt_of_le_of_lt (Nat.mul_le_mul (hx i hi) (hy j hj)) (by decide)
  unfold multiply columns Digits.product
  apply congrArg₂ Digits.mk
  · simp only
    unfold column
    rw [RadiusDigits.mul]
    apply extract
    intro j hj
    have e := bound j.1 (mem_product.mp hj).1 j.2 (mem_product.mp hj).2
    simp only [Nat.add_mul,Nat.mul_add] at e
    omega
  · simp only
    apply products
    intro i hi j hj
    have e := bound i hi j hj
    simp only [Nat.add_mul,Nat.mul_add] at e
    omega

end RadiusAlign
#print axioms RadiusAlign.packed_product
