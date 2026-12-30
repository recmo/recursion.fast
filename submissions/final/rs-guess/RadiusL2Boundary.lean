import RadiusL2BlockEndpoints
import RadiusL2Tail

namespace RadiusL2.Block
open RadiusHistory RadiusHistory.Law Finset RadiusCollect
noncomputable section

def edge (i : ℕ) (x : ℝ) := (1-x)^(i-1)*(2+((i:ℝ)-2)*x)

theorem step {i : ℕ} (hi : 0 < i) (x : ℝ) :
    edge i x-edge (i+1) x = x*(1-nextHit i x) := by
  cases i with
  | zero => omega
  | succ i =>
    unfold edge nextHit firstHit
    rw [Nat.succ_sub_one,Nat.succ_sub_one,pow_succ]
    push_cast
    ring

theorem telescope {a : ℕ} (ha : 0 < a) (n : ℕ) (x : ℝ) :
    edge a x-edge (a+n) x = x*((n:ℝ)-∑ i ∈ range n, nextHit (a+i) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,← Nat.add_assoc,Nat.cast_succ]
    linarith only [ih,step (show 0 < a+n by omega) x]

def weight {n : ℕ} (_ : Fin n) : ℝ := 1/n
def mean (a n : ℕ) (x : ℝ) := avg weight (fun i : Fin n => nextHit (a+i.val) x)

theorem mass {n : ℕ} (hn : 0 < n) : ∑ i : Fin n, weight i = 1 := by
  simp only [weight,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem formula {a n : ℕ} (ha : 0 < a) (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    mean a n x = 1-(edge a x-edge (a+n) x)/(n*x) := by
  rw [telescope ha]
  unfold mean avg weight
  rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun i => nextHit (a+i) x) n]
  field_simp
  ring

theorem at_zero (a n : ℕ) : mean a n 0 = 0 := by
  simp [mean,avg,nextHit,firstHit]

theorem grow {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : Monotone (fun i => nextHit i x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [next_step]
  linarith only [mul_le_mul_of_nonneg_left (next_le i hx).1 hx.1]

theorem increase (a n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    mean a n x ≤ mean a n y := by
  unfold mean avg
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (next_mono _ hx h hy) (by unfold weight; positivity)

theorem mean_le {a n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    mean a n x ≤ 1 := by
  apply le_trans _ (avg_one (mass hn) 1).le
  unfold mean avg
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left ((next_le _ hx).1.trans (next_le _ hx).2)
    (by unfold weight; positivity)

theorem spread {a n : ℕ} {x y z : ℝ} (hx : 0 ≤ x) (xz : x ≤ z) (zy : z ≤ y)
    (hy : y ≤ 1) (i : Fin n) :
    nextHit a x ≤ nextHit (a+i.val) z ∧ nextHit (a+i.val) z ≤ nextHit (a+n-1) y :=
  ⟨(grow ⟨hx,xz.trans (zy.trans hy)⟩ (Nat.le_add_right a i.val)).trans
    (next_mono _ hx xz (zy.trans hy)),
   (next_mono _ (hx.trans xz) zy hy).trans
    (grow ⟨hx.trans (xz.trans zy),hy⟩ (by omega : a+i.val ≤ a+n-1))⟩

end
end RadiusL2.Block
#print axioms RadiusL2.Block.formula
