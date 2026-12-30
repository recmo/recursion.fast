import RadiusAuxDot
import RadiusAuxWeights

namespace RadiusAuxDot
open Finset

def digit (r n : ℕ) (g : ℕ → ℕ) :=
  cash r + ∑ i ∈ range n, weight (entry r i) * g (entry r i)

def target (r n : ℕ) :=
  K + ∑ i ∈ range n, weight (entry r i) * Q

def score (r : ℕ) (g : ℕ → ℕ) : ℤ :=
  (cash r : ℤ) - K + ∑ i ∈ range (count r),
    (weight (entry r i) : ℤ) * ((g (entry r i) : ℤ) - Q)

theorem expand_run (r n : ℕ) :
    run r n = (digit r n left + B * digit r n right, target r n) := by
  induction n with
  | zero =>
    change (cash r * (B + 1), K) = _
    simp [digit, target]
    ring
  | succ n ih =>
    let v := entry r n
    change ((run r n).1 + weight v * (left v + B * right v),
      (run r n).2 + weight v * Q) = _
    rw [ih]
    simp only [digit, target, sum_range_succ, Prod.mk.injEq, v]
    constructor <;> ring

theorem low_lt (r : ℕ) : digit r (count r) left < B := by
  have hc : count r < 32 := Nat.mod_lt _ (by decide)
  have hf : cash r < 2^169 := Nat.mod_lt _ (by decide)
  have h : digit r (count r) left ≤ cash r + count r * (2^96 * 2^64) := by
    unfold digit
    apply Nat.add_le_add_left
    convert sum_le_sum (s := range (count r)) (fun i _ =>
      Nat.mul_le_mul (Nat.le_of_lt (show weight (entry r i) < 2^96 from Nat.mod_lt _ (by decide)))
        (Nat.le_of_lt (show left (entry r i) < 2^64 from Nat.mod_lt _ (by decide)))) using 1
    simp
  unfold B
  omega

theorem positive (r : ℕ) (g : ℕ → ℕ) :
    target r (count r) < digit r (count r) g ↔ 0 < score r g := by
  rw [← Int.ofNat_lt]
  unfold target digit score
  push_cast
  simp only [mul_sub, sum_sub_distrib]
  omega

theorem sound (r : ℕ) :
    check r = true ↔ 0 < score r left ∧ 0 < score r right := by
  simp only [check, expand_run, Bool.and_eq_true, Nat.blt_eq]
  change target r (count r) < (digit r (count r) left + B * digit r (count r) right) % B ∧
    target r (count r) < (digit r (count r) left + B * digit r (count r) right) / B ↔ _
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (low_lt r),
    Nat.add_mul_div_left _ _ (by decide : 0 < B), Nat.div_eq_of_lt (low_lt r),
    zero_add, positive, positive]

end RadiusAuxDot
