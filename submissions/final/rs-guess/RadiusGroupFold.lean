import RadiusIncome
import RadiusPriced

namespace RadiusShorten.Grouped
open RadiusHistory Finset
noncomputable section

/-- Slot zero has no prior hits at either threshold. -/
theorem first_empty {α ι : Type} [Fintype α] [Fintype ι] (P : Maximum α ι)
    (k : ℕ) (p : Deletion.Price) : Deletion.slot P 0 k p = 0 := by
  have ha : 0 ≤ (k:ℝ)/P.m := by positivity
  simp [Deletion.slot,Deletion.reward,Law.tail,Law.future,Law.threshold,Law.draws,
    Maximum.fraction,avg,min_eq_left ha]

variable {γ : Type} (bid : γ → Bid) (pay : ℕ → Bid → ℤ → ℝ)

def groupAmount (start : ℕ) (g : Bid) (tail : ℤ) :=
  ∑ i : Fin g.count, pay (start+i.val) g (tail + (↑(g.count-(i.val+1):ℕ):ℤ)*g.miss)

def foldAmount : ℕ → List γ → ℝ
  | _, [] => 0
  | start, g::gs =>
      groupAmount pay start (bid g) (totalMiss (gs.map bid)) +
      foldAmount (start+(bid g).count) gs

theorem fold_eq (gs : List γ) (start : ℕ) :
    let bs := gs.map bid
    ∑ i ∈ range (size bs), pay (start+i) (select bs i) (after bs (i+1)) =
      foldAmount bid pay start gs := by
  induction gs generalizing start with
  | nil => simp [size,foldAmount]
  | cons g gs ih =>
    simp only [List.map_cons,size,foldAmount,sum_range_add,groupAmount]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro i _
      have le : i.val+1 ≤ (bid g).count := i.isLt
      rw [select,lookup,ite_eq_left i.isLt,after,ite_eq_left le]
    · rw [← ih]
      apply sum_congr rfl
      intro i _
      rw [select,lookup,ite_eq_right (by omega : ¬ (bid g).count+i < (bid g).count),
        after_rest _ _ (by omega),Nat.add_sub_cancel_left,
        show (bid g).count+i+1-(bid g).count = i+1 by omega,Nat.add_assoc]
      rfl

variable {α ι : Type} [Fintype α] [Fintype ι] (P : Maximum α ι)

def slotPay (k f rank : ℕ) (i : ℕ) (g : Bid) (tail : ℤ) :=
  Deletion.slot P i k (g.price k f rank tail)

theorem by_groups {b : Design} (h : b.Valid) (gs : List γ) (eq : b.gs = gs.map bid) :
    (∑ i ∈ range b.t, Deletion.slot P i b.R.p.k (b.rate i)) =
    foldAmount bid (slotPay P b.R.p.k b.f b.rank) 1 gs := by
  rw [h.length,add_comm,sum_range_succ',first_empty,add_zero]
  simp only [Design.rate,Design.group,Nat.add_sub_cancel,eq]
  rw [← fold_eq]
  exact sum_congr rfl fun i _ => by rw [Nat.add_comm i 1]; rfl

end
end RadiusShorten.Grouped
#print axioms RadiusShorten.Grouped.by_groups
