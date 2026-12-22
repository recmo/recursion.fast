import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max

namespace Packed674
open Finset

/-- Multiply-high, parametrized by the size of the uniform source. -/
def position (s n x : Nat) := x*n/s

theorem in_range {s n x : Nat} (h : x < s) (hn : 0 < n) :
    position s n x < n := by
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < s)).2
  rw [Nat.mul_comm n]
  exact Nat.mul_lt_mul_of_pos_right h hn

/-- Two draws hitting one bucket differ by less than ceil(s/n). -/
theorem diameter {s n x y : Nat} (hs : 0 < s) (hn : 0 < n)
    (same : position s n x = position s n y) :
    y < x + (s+n-1)/n := by
  unfold position at same
  have hx := Nat.div_mul_le_self (x*n) s
  have hy := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self (y*n/s))
  rw [← same, Nat.succ_mul] at hy
  have cover := Nat.mod_add_div (s+n-1) n
  have small := Nat.mod_lt (s+n-1) hn
  apply Nat.lt_of_mul_lt_mul_right (a := n)
  rw [Nat.add_mul, Nat.mul_comm ((s+n-1)/n)]
  omega

theorem bucket_bound (s n j : Nat) (hs : 0 < s) (hn : 0 < n) :
    ((range s).filter fun x => position s n x = j).card ≤ (s+n-1)/n := by
  let a := (range s).filter fun x => position s n x = j
  change a.card ≤ _
  by_cases h : a.Nonempty
  · have sub : a ⊆ Ico (a.min' h) (a.min' h + (s+n-1)/n) := by
      intro y hy
      exact mem_Ico.mpr ⟨min'_le _ _ hy, diameter hs hn
        ((mem_filter.mp (min'_mem _ h)).2.trans (mem_filter.mp hy).2.symm)⟩
    exact (card_le_card sub).trans (by simp [Nat.card_Ico])
  · simp [not_nonempty_iff_eq_empty.mp h]

end Packed674
