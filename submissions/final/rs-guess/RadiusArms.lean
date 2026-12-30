import RadiusAlgebra
import RadiusAffine

namespace RadiusArms
open RadiusSlotWord RadiusAlign
noncomputable section

def lane (v : ℕ → ℕ → ℕ) (i : ℕ) := fun j => v j i

def products (cs : List Correction) (v : ℕ → ℕ) :=
  List.rec (motive := fun _ => ℕ) 0
    (fun c _ rest => Nat.add (Nat.mul c.coefficient (v c.index)) rest) cs

theorem products_eq (cs : List Correction) (v : ℕ → ℕ → ℕ) :
    products cs (fun j => column (v j)) = column (fun i => dot cs (lane v i)) := by
  induction cs with
  | nil => simp [products,dot,column,RadiusDigits.pack]
  | cons c cs ih =>
    change c.coefficient * column (v c.index) +
        products cs (fun j => column (v j)) =
      column (fun i => c.coefficient * v c.index i + dot cs (lane v i))
    rw [RadiusAffine.scalar,ih]
    exact RadiusDigits.add _ _ _ _ _

def plus (n u : ℕ) (v : ℕ → ℕ) :=
  let s := unpackSlot n
  let a := G - D*(K+10*s.center) + K*weight s.plus
  Nat.sub (Nat.add (a * column (fun _ => 1)) (Nat.mul D u)) (products s.plus v)

def minus (n l : ℕ) (v : ℕ → ℕ) :=
  let s := unpackSlot n
  let b := G + D*(K+10*s.center) + K*weight s.minus
  Nat.sub (b * column (fun _ => 1)) (Nat.add (Nat.mul D l) (products s.minus v))

def x (n : ℕ) (u : ℕ → ℕ) (v : ℕ → ℕ → ℕ) (i : ℕ) :=
  let s := unpackSlot n
  upper (10*s.center) (u i) s.plus (lane v i)

def y (n : ℕ) (l : ℕ → ℕ) (v : ℕ → ℕ → ℕ) (i : ℕ) :=
  let s := unpackSlot n
  lower (10*s.center) (l i) s.minus (lane v i)

theorem packed (n : ℕ) (l u : ℕ → ℕ) (v : ℕ → ℕ → ℕ)
    (hl : ∀ i ∈ lanes, l i ≤ 2*K) (hu : ∀ i ∈ lanes, u i ≤ 2*K)
    (hv : ∀ j, ∀ i ∈ lanes, v j i ≤ 2*K) :
    plus n (column u) (fun j => column (v j)) = column (x n u v) ∧
    minus n (column l) (fun j => column (v j)) = column (y n l v) ∧
    ∀ i ∈ lanes, x n u v i < G+G/2 ∧ G/2 ≤ y n l v i ∧ y n l v i < 2*G := by
  have fit (i) (hi : i ∈ lanes) :
      G/2 ≤ x n u v i ∧ x n u v i < G+G/2 ∧ G/2 ≤ y n l v i ∧ y n l v i < G+G/2 := by
    exact arms n (l i) (u i) (lane v i) (hl i hi) (hu i hi) (fun j => hv j i hi)
  refine ⟨?_,?_,fun i hi => by have := fit i hi; unfold G at *; omega⟩
  · simp only [plus,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,RadiusAffine.constCol,RadiusAffine.scalar D,products_eq]
    unfold column
    rw [RadiusDigits.add]
    apply RadiusAffine.sub
    intro i hi
    have low := (fit i hi).1
    simp only [x,upper,G] at low ⊢
    omega
  · simp only [minus,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,RadiusAffine.constCol,RadiusAffine.scalar D,products_eq]
    unfold column
    rw [RadiusDigits.add]
    apply RadiusAffine.sub
    intro i hi
    have low := (fit i hi).2.2.1
    simp only [y,lower,G] at low ⊢
    omega

end
end RadiusArms
#print axioms RadiusArms.packed
