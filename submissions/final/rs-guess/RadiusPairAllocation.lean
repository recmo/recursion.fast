import RadiusPairLines
import RadiusPairReward

namespace RadiusHistory.AuxDebit.PairCheck
open Finset
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι]

/-- Choose one passing interval for every site. Zero-frequency sites
still need a debit bound but carry no weight in the score. -/
structure Allocation (P : Maximum α ι) (w : Row) (tab : ℕ) where
  l : ι → ℕ
  h : ι → ℕ
  order : ∀ j, l j < h j
  cap : ∀ j, h j ≤ M
  left : ∀ j, coord (l j) ≤ P.polynomial.law.y j
  right : ∀ j, P.polynomial.law.y j ≤ coord (h j)
  strict : ∀ j, 0 < P.p j → 0 < w.income tab (l j) (h j) (P.polynomial.law.y j)

variable (P : Maximum α ι) (w : Row)

theorem select {tab : ℕ} (ok : w.Passes tab) : Nonempty (Allocation P w tab) := by
  let L := P.polynomial.law
  have sites (j : ι) := ok (L.y j) (frequency_bounds L j).1 (frequency_bounds L j).2
  choose l h order cap left right good using sites
  refine ⟨⟨l,h,order,cap,left,right,?_⟩⟩
  intro j hj
  change 0 < L.y j / (P.m:ℝ) at hj
  have hy : 0 < L.y j := lt_of_not_ge fun h =>
    hj.not_ge (div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _))
  have score := good j
  rw [undo w tab (l j) (h j) (L.y j) hy] at score
  exact pos_of_mul_pos_right score (by positivity)

variable (T : Floor.Table (P.polynomial.law.eta/4))
    (A : Allocation P w T.word)

def paymentAt (a δ : ℝ) (t : ℕ) (j : ι) :=
  let h := fun i => P.polynomial.law.tail i 2 j
  let g := blocks T w.c w.b t (A.l j) (A.h j)
  Crossing.estimate h a S w.c w.b t + g.gain h w.c w.b t - δ

theorem reward_bound (a δ : ℝ) (t : ℕ)
    (pc : 2 ≤ w.c) (lt : w.c < w.b) (side : t = w.c ∨ w.b ≤ t)
    (hc : avg P.p (P.polynomial.law.tail w.c 2) ≤ a)
    (hb : a ≤ avg P.p (P.polynomial.law.tail w.b 2))
    (hδ : 0 ≤ δ) (cost : P.polynomial.law.eta ≤ δ^2) :
    avg P.p (paymentAt P w T A a δ t) ≤ ∑ i ∈ range t, reward P a i := by
  have cover (j : ι) := covers T P.polynomial.law j (A.order j).le (A.cap j)
    pc (pc.trans lt.le) (show w.c ≤ t by omega) (A.left j) (A.right j)
  have const : avg P.p (fun _ => δ) = δ := by
    rw [avg,← sum_mul,P.pmass,one_mul]
  unfold paymentAt
  simp only [Law.avg_sub,const]
  exact Crossing.clip_pair P a δ S w.c w.b t (by decide) pc lt side hc hb hδ cost
    (fun j => blocks T w.c w.b t (A.l j) (A.h j)) cover

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.reward_bound
