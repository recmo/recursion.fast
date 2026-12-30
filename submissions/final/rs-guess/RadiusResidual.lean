import RadiusAlign

namespace RadiusResidual
open Finset RadiusDigits RadiusAlign

def G : ℕ := 2^60
def positive (x : ℕ) :=
  let v := x &&& column (fun _ => G)
  x &&& (v - (v >>> 60))

theorem laneBit (x : ℕ → ℕ) (bound : ∀ i ∈ lanes, x i < 2^98)
    (k u : ℕ) (hu : u < 224) :
    (column x).testBit (224*k+u) =
      (∑ i ∈ lanes, if atLane i = k then x i else 0).testBit u := by
  rw [← bit hu,show 2^224 = B from rfl, column, read k (small bound)]

theorem land {x y z : ℕ → ℕ} (hx : ∀ i ∈ lanes, x i < 2^98)
    (hy : ∀ i ∈ lanes, y i < 2^98) (hz : ∀ i ∈ lanes, z i < 2^98)
    (eq : ∀ i ∈ lanes, x i &&& y i = z i) : column x &&& column y = column z := by
  apply Nat.eq_of_testBit_eq
  intro j
  let k := j/224
  let u := j%224
  have hu : u < 224 := Nat.mod_lt j (by decide)
  have e : j = 224*k+u := (Nat.div_add_mod j 224).symm
  rw [Nat.testBit_and,e]
  by_cases h : ∃ i ∈ lanes, atLane i = k
  · obtain ⟨i,hi,he⟩ := h
    have unique (m) (hm : m ∈ lanes) : atLane m = k ↔ m = i :=
      ⟨fun a => inj hm hi (a.trans he.symm),by rintro rfl; exact he⟩
    rw [← bit hu,← bit hu,← bit hu,show 2^224 = B from rfl]
    unfold column
    rw [present k (small hx) i hi unique,present k (small hy) i hi unique,
        present k (small hz) i hi unique,← Nat.testBit_and,eq i hi]
  · have off (f : ℕ → ℕ) (hf : ∀ i ∈ lanes, f i < 2^98) :
        (column f).testBit (224*k+u) = false := by
      rw [laneBit f hf k u hu,sum_eq_zero (fun i hi => ite_eq_right (fun a => h ⟨i,hi,a⟩))]
      simp
    rw [off x hx,off y hy,off z hz]
    rfl

theorem flag (x : ℕ) (h : x < 2*G) :
    x &&& G = (if G ≤ x then 1 else 0) * G := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,G,Nat.testBit_two_pow]
  by_cases e : j = 60
  · subst j
    simp only [decide_true,Bool.and_true]
    split
    · rename_i yes
      rw [one_mul,Nat.testBit_two_pow,Nat.testBit_eq_decide_div_mod_eq]
      unfold G at h
      rw [decide_eq_true (by omega : x / 2^60 % 2 = 1)]
      decide
    · rename_i no
      rw [zero_mul,Nat.testBit_lt_two_pow (Nat.lt_of_not_ge no)]
      simp
  · rw [decide_eq_false (Ne.symm e),Bool.and_false]
    split
    · rw [one_mul,Nat.testBit_two_pow,decide_eq_false (Ne.symm e)]
    · simp

theorem relu (x : ℕ → ℕ) (bound : ∀ i ∈ lanes, x i < 2*G) :
    positive (column x) = column (fun i => x i - G) := by
  let f (i : ℕ) : ℕ := if G ≤ x i then 1 else 0
  have smallX (i) (hi : i ∈ lanes) := lt_trans (bound i hi) (by decide : 2*G < 2^98)
  have v : column x &&& column (fun _ => G) = column f * G := by
    have e : column f * G = column (fun i => f i * G) := by
      simp only [column,pack,sum_mul,mul_assoc]
    rw [e]
    apply land smallX (fun _ _ => by decide) _ (fun i hi => flag _ (bound i hi))
    intro i _
    split <;> decide
  unfold positive
  simp only [v,Nat.shiftRight_eq_div_pow,show 2^60 = G from rfl,
    Nat.mul_div_cancel _ (by decide : 0 < G)]
  have splitMask : column f * G - column f = column (fun i => f i * (G-1)) := by
    rw [← Nat.mul_sub_one]
    simp only [column,pack,sum_mul,mul_assoc]
  rw [splitMask]
  apply land smallX
  · intro i _
    unfold f
    split <;> decide
  · exact fun i hi => lt_of_le_of_lt (Nat.sub_le _ _) (smallX i hi)
  · intro i hi
    unfold f
    split
    · rename_i yes
      unfold G at yes
      rw [one_mul,G,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_sub_mod yes]
      exact Nat.mod_eq_of_lt (by have := bound i hi; unfold G at *; omega)
    · rename_i no
      simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge no)]

def residual (x y : ℕ) :=
  let p := positive x
  p + positive (y-p)

/-- Both arguments carry the same bias G. Leave half that bias for
the intermediate subtraction so that no lane borrows. -/
theorem maximum (x y : ℕ → ℕ)
    (hx : ∀ i ∈ lanes, x i < G+G/2)
    (hy : ∀ i ∈ lanes, G/2 ≤ y i ∧ y i < 2*G) :
    residual (column x) (column y) =
      column (fun i => max (x i - G) (y i - G)) := by
  let p (i : ℕ) := x i - G
  have eq : column y - column p = column (fun i => y i - p i) := by
    apply Nat.sub_eq_of_eq_add
    unfold column
    rw [RadiusDigits.add]
    apply sum_congr rfl
    intro i hi
    have le : p i ≤ y i := by
      have := hx i hi
      have := (hy i hi).1
      unfold p
      omega
    exact congrArg (fun z => B^atLane i * z) (Nat.sub_add_cancel le).symm
  have left : positive (column x) = column p :=
    relu x (fun i hi => by have := hx i hi; omega)
  unfold residual
  simp only [left,eq]
  rw [relu _ (fun i hi => lt_of_le_of_lt (Nat.sub_le _ _) (hy i hi).2)]
  unfold column
  rw [RadiusDigits.add]
  apply sum_congr rfl
  intro i _
  apply congrArg (fun z => B^atLane i * z)
  change p i + (y i - p i - G) = max (x i - G) (y i - G)
  unfold p
  omega

end RadiusResidual
#print axioms RadiusResidual.maximum
