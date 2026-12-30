import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace RadiusDigits
open Finset
variable {ι : Type} {s : Finset ι} {p c : ι → ℕ} {B : ℕ}

def pack (B : ℕ) (s : Finset ι) (p c : ι → ℕ) :=
  ∑ i ∈ s, B^(p i)*c i

def digit (B k x : ℕ) := x/B^k%B

/-- Only the combined coefficient at the selected exponent is read.
A bound on total mass avoids counting collisions at all other exponents. -/
theorem read (k : ℕ) (h : ∑ i ∈ s, c i < B) :
    digit B k (pack B s p c) = ∑ i ∈ s, if p i = k then c i else 0 := by
  have hb : 0 < B := Nat.zero_lt_of_lt h
  let lo (i : ι) := if p i < k then B^(p i)*c i else 0
  let mid (i : ι) := if p i = k then c i else 0
  let hi (i : ι) := if k < p i then B^(p i-(k+1))*c i else 0
  have split (i : ι) : B^(p i)*c i = lo i + B^k*(mid i+B*hi i) := by
    rcases lt_trichotomy (p i) k with l|e|g
    · simp [lo,mid,hi,l,l.ne,not_lt.mpr l.le]
    · simp [lo,mid,hi,e]
    · simp only [lo,mid,hi,g,g.ne',not_lt.mpr g.le,ite_true,ite_false,zero_add]
      rw [← mul_assoc,← pow_succ,← mul_assoc,← pow_add,Nat.add_sub_of_le g]
  have small : ∑ i ∈ s, lo i < B^k := by
    apply Nat.lt_of_mul_lt_mul_left (a := B)
    calc
      _ = ∑ i ∈ s, B*lo i := mul_sum _ _ _
      _ ≤ ∑ i ∈ s, B^k*c i := by
        apply sum_le_sum
        intro i _
        unfold lo
        split
        · rename_i hl
          rw [← mul_assoc,← pow_succ']
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb hl)
        · simp
      _ = B^k * ∑ i ∈ s, c i := (mul_sum _ _ _).symm
      _ < B * B^k := by rw [mul_comm B]; exact Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos hb)
  have md : ∑ i ∈ s, mid i < B := by
    refine lt_of_le_of_lt (sum_le_sum ?_) h
    intro i _
    unfold mid
    split <;> simp
  unfold pack digit
  simp_rw [split,sum_add_distrib,← mul_sum]
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos hb), Nat.div_eq_of_lt small,zero_add,
    sum_add_distrib,← mul_sum,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt md]

theorem present (k : ℕ) (h : ∑ i ∈ s, c i < B) (i : ι) (hi : i ∈ s)
    (unique : ∀ j ∈ s, p j = k ↔ j = i) :
    digit B k (pack B s p c) = c i := by
  classical
  rw [read k h]
  exact (sum_congr rfl fun j hj => if_congr (unique j hj) rfl rfl).trans
    ((sum_ite_eq' s i c).trans (ite_eq_left hi))

theorem bit {b t : ℕ} (ht : t < b) (k x : ℕ) :
    (digit (2^b) k x).testBit t = x.testBit (b*k+t) := by
  rw [digit,← pow_mul,Nat.testBit_mod_two_pow,decide_eq_true ht,Bool.true_and,
    ← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]

/-- Keep width w within every selected digit, after a shift of o
whole digits and u bits. This also handles the mirror product. -/
theorem mask {b w u o x : ℕ} (hb : 0 < b) (fit : u+w ≤ b)
    (hp : Set.InjOn p s)
    (cm : ∑ _ ∈ s, (2^w-1) < 2^b) (cc : ∑ i ∈ s, c i < 2^b)
    (size : ∀ i ∈ s, c i < 2^w)
    (h : ∀ i ∈ s, digit (2^b) (o+p i) x / 2^u = c i) :
    (x >>> (b*o+u)) &&& pack (2^b) s p (fun _ => 2^w-1) = pack (2^b) s p c := by
  apply Nat.eq_of_testBit_eq
  intro j
  let k := j/b
  let t := j%b
  have eq : j = b*k+t := (Nat.div_add_mod j b).symm
  have ht : t < b := Nat.mod_lt j hb
  rw [Nat.testBit_and,eq,← bit ht k (pack (2^b) s p (fun _ => 2^w-1)),← bit ht k (pack (2^b) s p c)]
  by_cases live : ∃ i ∈ s, p i = k
  · obtain ⟨i,hi,e⟩ := live
    have unique (j) (hj : j ∈ s) : p j = k ↔ j = i :=
      ⟨fun h => hp hj hi (h.trans e.symm),by rintro rfl; exact e⟩
    rw [present k cm i hi unique,present k cc i hi unique,Nat.testBit_two_pow_sub_one]
    by_cases small : t < w
    · rw [decide_eq_true small,Bool.and_true,← h i hi,← Nat.shiftRight_eq_div_pow,
        Nat.testBit_shiftRight,Nat.testBit_shiftRight,bit (show u+t < b by omega),e]
      rw [mul_add]
      congr 1
      omega
    · have lt := lt_of_lt_of_le (size i hi) (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.le_of_not_gt small))
      rw [decide_eq_false small,Bool.and_false,Nat.testBit_lt_two_pow lt]
  · have off (f : ι → ℕ) (bound : ∑ i ∈ s, f i < 2^b) :
        digit (2^b) k (pack (2^b) s p f) = 0 := by
      rw [read k bound]
      exact sum_eq_zero fun i hi => ite_eq_right fun e => live ⟨i,hi,e⟩
    rw [off _ cm,off _ cc]
    simp

theorem add (B : ℕ) (s : Finset ι) (p c d : ι → ℕ) :
    pack B s p c + pack B s p d = pack B s p (fun i => c i+d i) := by
  simp only [pack,mul_add,sum_add_distrib]

theorem mul (B : ℕ) (s : Finset ι) (p q c d : ι → ℕ) :
    pack B s p c * pack B s q d =
      pack B (s ×ˢ s) (fun i => p i.1+q i.2) (fun i => c i.1*d i.2) := by
  simp only [pack,sum_product,sum_mul,mul_sum,pow_add]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl

end RadiusDigits
#print axioms RadiusDigits.mask
