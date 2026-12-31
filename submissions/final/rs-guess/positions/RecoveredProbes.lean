import PackedBundle0312
import PackedBundle0335

namespace RecoveredProbes
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive ProbePath
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters
open scoped NNReal
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

open scoped Classical in
theorem repeats (S : Type) [Fintype S] (hs : Fintype.card S = 2^64)
    {n : Nat} (hn : n ∈ [12582912,6029312,2490368]) :
    Fintype.card {w : Fin n → S // Repeats 16 w} * 2^264 ≤ Fintype.card S ^ n := by
  have size : n^16 * n^16 ≤ 2^760 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  apply Nat.le_of_mul_le_mul_right _ (show (0:Nat) < 2^760 by positivity)
  rw [Nat.mul_assoc, show (2:Nat)^264 * 2^760 = Fintype.card S ^ 16 by rw [hs]; decide]
  refine (repeat_count n 16 S).trans ?_
  rw [Nat.mul_comm (Fintype.card S ^ n)]
  exact Nat.mul_le_mul_right _ size

-- Even the original recovered proof's larger allowance, plus three
-- duplicate events, fits the release joint-domain debit at scale 2^-264.
theorem domain_budget : (1309:Nat) + 3*2^16 ≤ 124*2^16 := by decide

-- The third L0 fold adds no fresh sample. The live set stays at nine.
def first : ProbePath 3 7 :=
  .step 1 1 57318 (.step 1 1 57318 (.step 0 1 57318 (.last 171977)))
def middle : ProbePath 3 6 :=
  .step 1 1188 1149 (.step 1 1280 1149 (.step 1 1380 1149 (.last 1486)))
def last : ProbePath 3 6 :=
  .step 1 13 20 (.step 1 19 20 (.step 1 27 20 (.last 40)))

theorem valid : first.valid ∧ middle.valid ∧ last.valid := by
  simp [first,middle,last,ProbePath.valid]

theorem spare :
    mass 24837 (2^80) first + 1 / 2^256 ≤ reserve 57318 ∧
    mass 1555 (2^77) middle + 1 / 2^256 ≤ reserve 1149 ∧
    mass 100 (2^76) last + 1 / 2^256 ≤ reserve 20 := by
  refine ⟨?_,?_,?_⟩ <;>
    norm_num [mass,first,middle,last,seedRate,tripleCount,tripleFloor,
      ProbePath.reserve,ProbePath.cutoff,card_E2] <;>
    rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> norm_num

end RecoveredProbes
