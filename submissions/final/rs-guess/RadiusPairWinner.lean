import RadiusPairAllocation
import RadiusAuxMean

namespace RadiusHistory.AuxDebit.PairCheck
open Finset
noncomputable section

variable {α ι β : Type} [Fintype α] [Fintype ι]
    (P : Maximum α ι) (w : Row) (T : Floor.Table (P.polynomial.law.eta/4))
    (A : Allocation P w T.word) (a δ : ℝ)

def sitePay (q : Trial) (j : ι) :=
  let L := P.polynomial.law
  q.fee + q.R*(L.tail q.t 2 j / L.y j) +
    q.V*tailSum (fun n => L.tail n 2 j) q.t +
    q.J*paymentAt P w T A a δ q.t j

def earned (q : Trial) :=
  let L := P.polynomial.law
  q.fee + q.R * avg P.p (fun j => L.tail q.t 2 j / L.y j) +
    q.V * avg P.p (fun j => tailSum (fun n => L.tail n 2 j) q.t) +
    q.J * ∑ n ∈ range q.t, reward P a n

theorem transfer (q : Trial) (pc : 2 ≤ w.c) (lt : w.c < w.b)
    (side : q.t = w.c ∨ w.b ≤ q.t) (nn : 0 ≤ q.J)
    (hc : avg P.p (P.polynomial.law.tail w.c 2) ≤ a)
    (hb : a ≤ avg P.p (P.polynomial.law.tail w.b 2))
    (hδ : 0 ≤ δ) (cost : P.polynomial.law.eta ≤ δ^2) :
    avg P.p (sitePay P w T A a δ q) ≤ earned P a q := by
  have add (f k : ι → ℝ) : avg P.p (fun j => f j + k j) = avg P.p f + avg P.p k := by
    simp only [avg,mul_add,sum_add_distrib]
  have const (z : ℝ) : avg P.p (fun _ => z) = z := by
    rw [avg,← sum_mul,P.pmass,one_mul]
  change avg P.p (fun j => sitePay P w T A a δ q j) ≤ _
  simp only [sitePay,add,Law.avg_mul,const,earned]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (reward_bound P w T A a δ q.t pc lt side hc hb hδ cost) nn)

theorem support (ρ : ℝ) (pos : 0 ≤ ρ) (size : ρ * Fintype.card ι ≤ P.m) :
    avg P.p (fun j => ρ/P.polynomial.law.y j) ≤ 1 := by
  have hm : 0 < (P.m:ℝ) := by exact_mod_cast P.hm
  apply le_trans (b := ∑ _j : ι, ρ / P.m)
  · apply sum_le_sum
    intro j _
    rcases (P.ppos j).eq_or_lt with h|h
    · rw [← h,zero_mul]
      exact div_nonneg pos hm.le
    · let y := P.polynomial.law.y j
      change 0 < y / (P.m:ℝ) at h
      have hy : 0 < y := lt_of_not_ge fun le =>
        h.not_ge (div_nonpos_of_nonpos_of_nonneg le hm.le)
      change y / P.m * (ρ / y) ≤ ρ / P.m
      exact le_of_eq (by field_simp)
  · simp only [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc]
    rw [div_le_one hm,mul_comm]
    exact size

/-- The site comparison is the only link needed from the integer price
data. The last crossing can be excluded by an empty trial set. -/
theorem winner (v : Cell.Dual) (ρ : ℝ) (I : Finset β) (q : β → Trial)
    (pos : 0 ≤ ρ) (size : ρ * Fintype.card ι ≤ P.m) (hy : 0 ≤ v.y)
    (frequency : avg P.p P.polynomial.law.y ≤ a)
    (pc : 2 ≤ w.c) (lt : w.c < w.b ∨ I = ∅)
    (metadata : ∀ i ∈ I, ((q i).t = w.c ∨ w.b ≤ (q i).t) ∧ 0 ≤ (q i).J)
    (hc : avg P.p (P.polynomial.law.tail w.c 2) ≤ a)
    (hb : a ≤ avg P.p (P.polynomial.law.tail w.b 2) ∨ (I = ∅ ∧ v.l = 0))
    (hδ : 0 ≤ δ) (cost : P.polynomial.law.eta ≤ δ^2)
    (compare : ∀ j, 0 < P.p j →
      w.income T.word (A.l j) (A.h j) (P.polynomial.law.y j) ≤
        Cell.atSite v ρ a w.c w.b (P.polynomial.law.y j) +
          ∑ i ∈ I, sitePay P w T A a δ (q i) j) :
    ∃ i ∈ I, 0 < earned P a (q i) := by
  let L := P.polynomial.law
  have e (k : ℕ) : (fun j => hit (k-1) (L.y j)) = L.tail k 2 := by
    funext j
    exact (tail_all L j k).symm
  have dual := Cell.dual_mean v ρ a w.c w.b P.pmass hy (support P ρ pos size)
    frequency (by rw [e]; exact hc) (by rw [e]; exact hb.imp_right And.right)
  obtain ⟨i,hi,positive⟩ := Cell.exists_trial v ρ a w.c w.b I
    (fun i => sitePay P w T A a δ (q i)) P.pmass P.ppos dual
    (fun j hj => (A.strict j hj).trans_le (compare j hj))
  have ne := Finset.nonempty_iff_ne_empty.mp (show I.Nonempty from ⟨i,hi⟩)
  exact ⟨i,hi,positive.trans_le (transfer P w T A a δ (q i) pc (lt.resolve_right ne)
    (metadata i hi).1 (metadata i hi).2 hc (hb.resolve_right fun h => ne h.1) hδ cost)⟩

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.winner
