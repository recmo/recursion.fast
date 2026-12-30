import RadiusResidual

namespace RadiusSign
open Finset RadiusDigits RadiusAlign

def H : ℕ := 2^214
def maskFor (s : Finset ℕ) := pack B s double (fun _ => H)
def exponent (ij : ℕ × ℕ) := atLane ij.1 + atLane ij.2

theorem selected {s : Finset ℕ} (hs : s ⊆ lanes) (z : ℕ)
    (ok : z &&& maskFor s = maskFor s) (i : ℕ) (hi : i ∈ s) :
    H ≤ digit B (double i) z := by
  have bound : ∑ _ ∈ s, H < B := by
    rw [sum_const,nsmul_eq_mul]
    have hn : s.card ≤ 16 := (card_le_card hs).trans_eq (card_range 16)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right H hn) (by decide)
  have readMask : digit B (double i) (maskFor s) = H := by
    apply present _ bound i hi
    intro j hj
    exact ⟨fun h => inj (hs hj) (hs hi) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h),
      fun e => congrArg double e⟩
  have bitMask : (maskFor s).testBit (224*double i+214) = true := by
    rw [← bit (by decide : 214 < 224),show 2^224 = B from rfl, readMask,H,Nat.testBit_two_pow]
    decide
  have test := congrArg (fun x : ℕ => x.testBit (224*double i+214)) ok
  simp only [Nat.testBit_and,bitMask,Bool.and_true] at test
  rw [← bit (by decide : 214 < 224)] at test
  apply Nat.le_of_not_gt
  intro small
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow small).symm.trans test)

/-- Charge every mixed product to the same budget. -/
theorem diagonal_digit (c : ℕ × ℕ → ℕ)
    (small : ∀ j ∈ lanes ×ˢ lanes, c j < 2*H) (i : ℕ) (hi : i ∈ lanes) :
    digit B (double i) (pack B (lanes ×ˢ lanes) exponent c) = c (i,i) := by
  have total : ∑ j ∈ lanes ×ˢ lanes, c j < B := by
    apply lt_of_le_of_lt (sum_le_sum (fun j hj => (small j hj).le))
    rw [sum_const,card_product,lanes,card_range,nsmul_eq_mul]
    decide
  apply present _ total (i,i) (mem_product.mpr ⟨hi,hi⟩)
  intro j hj
  obtain ⟨hl,hr⟩ := mem_product.mp hj
  constructor
  · intro eq
    obtain ⟨x,y⟩ := RadiusPositions.diagonal 4 j.1 j.2 i
      (mem_range.mp hl) (mem_range.mp hr) (mem_range.mp hi) eq
    exact Prod.ext x y
  · rintro rfl
    exact (two_mul _).symm

variable {ι : Type} (t : Finset ι) (w : ι → ℕ) (r : ι → ℕ → ℕ)

def debit (j : ℕ × ℕ) := ∑ k ∈ t, w k * (r k j.1 * r k j.2)
def score (a : ℕ → ℕ) :=
  column a * column (fun _ => 1) - ∑ k ∈ t, w k * (column (r k) * column (r k))

theorem expand (a : ℕ → ℕ) (fits : ∀ j ∈ lanes ×ˢ lanes, debit t w r j ≤ a j.1) :
    score t w r a =
      pack B (lanes ×ˢ lanes) exponent (fun j => a j.1 - debit t w r j) := by
  unfold score column
  simp only [RadiusDigits.mul,mul_one]
  have sub : ∑ k ∈ t, w k * pack B (lanes ×ˢ lanes) exponent
      (fun j => r k j.1 * r k j.2) = pack B (lanes ×ˢ lanes) exponent (debit t w r) := by
    simp only [pack,debit,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl
  unfold exponent at sub ⊢
  rw [sub]
  apply Nat.sub_eq_of_eq_add
  rw [RadiusDigits.add]
  exact sum_congr rfl fun j hj => congrArg (fun x => B ^ exponent j * x) (Nat.sub_add_cancel (fits j hj)).symm

/-- The selected bits imply positive scores in the requested lanes.
The affine column already includes H-1. -/
theorem positive (a : ℕ → ℕ) (fits : ∀ j ∈ lanes ×ˢ lanes, debit t w r j ≤ a j.1)
    (small : ∀ i ∈ lanes, a i < 2*H) {s : Finset ℕ} (hs : s ⊆ lanes)
    (ok : score t w r a &&& maskFor s = maskFor s) (i : ℕ) (hi : i ∈ s) :
    H + (∑ k ∈ t, w k * (r k i * r k i)) ≤ a i := by
  have h := selected hs _ ok i hi
  rw [expand t w r a fits,diagonal_digit _
    (fun j hj => lt_of_le_of_lt (Nat.sub_le _ _) (small _ (mem_product.mp hj).1)) i (hs hi)] at h
  change H + debit t w r (i,i) ≤ a i
  exact (Nat.add_le_add_right h _).trans_eq
    (Nat.sub_add_cancel (fits (i,i) (mem_product.mpr ⟨hs hi,hs hi⟩)))

/-- A single budget for the entire leaf suffices for every mixed
product, including pairs of unused lanes. -/
theorem budget (a : ℕ → ℕ) (g c : ℕ)
    (bounds : ∀ i ∈ lanes, H-1 ≤ a i + c ∧ a i ≤ H-1+c)
    (radius : ∀ k ∈ t, ∀ i ∈ lanes, r k i ≤ g)
    (room : c + g*g*(∑ k ∈ t, w k) < H-1)
    {s : Finset ℕ} (hs : s ⊆ lanes)
    (ok : score t w r a &&& maskFor s = maskFor s) (i : ℕ) (hi : i ∈ s) :
    H + (∑ k ∈ t, w k * (r k i * r k i)) ≤ a i := by
  apply positive t w r a _ _ hs ok i hi
  · intro j hj
    obtain ⟨hl,hr⟩ := mem_product.mp hj
    have le : debit t w r j ≤ g*g*(∑ k ∈ t, w k) := by
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      rw [mul_comm (g*g)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (radius k hk _ hl) (radius k hk _ hr))
    have := (bounds j.1 hl).1
    omega
  · intro j hj
    have := (bounds j hj).2
    omega

open RadiusResidual

def test (affine : ℕ) (x y : ι → ℕ) (mask : ℕ) :=
  let v := affine * column (fun _ => 1) -
    ∑ k ∈ t, w k * (residual (x k) (y k) * residual (x k) (y k))
  Nat.beq (v &&& mask) mask

/-- Run one sign test for a whole packet. Inputs x and y encode
the two signed correction arms plus G. -/
theorem signed (a : ℕ → ℕ) (c : ℕ) (x y : ι → ℕ → ℕ)
    (bounds : ∀ i ∈ lanes, H-1 ≤ a i + c ∧ a i ≤ H-1+c)
    (hx : ∀ k ∈ t, ∀ i ∈ lanes, x k i < G+G/2)
    (hy : ∀ k ∈ t, ∀ i ∈ lanes, G/2 ≤ y k i ∧ y k i < 2*G)
    (room : c + G*G*(∑ k ∈ t, w k) < H-1)
    {s : Finset ℕ} (hs : s ⊆ lanes)
    (ok : test t w (column a) (fun k => column (x k)) (fun k => column (y k))
      (maskFor s) = true) (i : ℕ) (hi : i ∈ s) :
    H + (∑ k ∈ t, w k * max (x k i - G) (y k i - G) ^ 2) ≤ a i := by
  let q (k : ι) (j : ℕ) := max (x k j - G) (y k j - G)
  have size (k : ι) (hk : k ∈ t) (j : ℕ) (hj : j ∈ lanes) : q k j ≤ G := by
    have := hx k hk j hj
    have := hy k hk j hj
    unfold q
    omega
  simp only [test,Nat.beq_eq] at ok
  have eq : (∑ k ∈ t, w k * (residual (column (x k)) (column (y k)) *
      residual (column (x k)) (column (y k)))) =
      ∑ k ∈ t, w k * (column (q k) * column (q k)) := by
    apply sum_congr rfl
    intro k hk
    rw [RadiusResidual.maximum (x k) (y k) (hx k hk) (hy k hk)]
  rw [eq] at ok
  simpa only [q,pow_two] using budget t w q a G c bounds size room hs ok i hi

end RadiusSign
#print axioms RadiusSign.signed
