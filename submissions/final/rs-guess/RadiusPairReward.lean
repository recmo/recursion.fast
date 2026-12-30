import RadiusPairChord
import RadiusAuxWeights

namespace RadiusHistory.AuxDebit.Crossing
open Finset
noncomputable section

def estimate (h : ℕ → ℝ) (a : ℝ) (S c b t : ℕ) :=
  tailSum h c + if t = c then 0 else
    ((t:ℝ)-c)*a + (ticks S c b:ℝ)/S*(h c-a)

variable {α ι : Type} [Fintype α] [Fintype ι]

theorem mean_estimate (P : Maximum α ι) (a : ℝ) (S c b t : ℕ) (ps : 0 < S)
    (pc : 2 ≤ c) (lt : c < b) (side : t = c ∨ b ≤ t)
    (hc : avg P.p (P.polynomial.law.tail c 2) ≤ a)
    (hb : a ≤ avg P.p (P.polynomial.law.tail b 2)) :
    avg P.p (fun j => estimate (fun i => P.polynomial.law.tail i 2 j) a S c b t) ≤
      ∑ i ∈ range t, min (avg P.p (P.polynomial.law.tail i 2)) a := by
  let L := P.polynomial.law
  let H := fun j i => L.tail i 2 j
  have pre : avg P.p (fun j => tailSum (H j) c) = tailSum (mean L P.p) c := by
    simp only [tailSum,mean,H,avg,mul_sum]
    rw [sum_comm]
  change avg P.p (fun j => estimate (H j) a S c b t) ≤ _
  rcases side with rfl|lateTrial
  · simp only [estimate,ite_true,add_zero,pre]
    apply le_of_eq
    apply sum_congr rfl
    intro i hi
    refine (min_eq_left (le_trans ?_ hc)).symm
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (mono L j (mem_range.mp hi).le) (P.ppos j)
  · have plus (f g : ι → ℝ) :
        avg P.p (fun j => f j + g j) = avg P.p f + avg P.p g := by
      simp only [avg,mul_add,sum_add_distrib]
    have const (u : ℝ) : avg P.p (fun _ => u) = u := by
      rw [avg,← sum_mul,P.pmass,one_mul]
    simp only [estimate,ite_eq_right (by omega : t ≠ c),plus,pre,Law.avg_mul,
      Law.avg_sub,const,← add_assoc]
    exact late L P.p P.ppos S c b t ps pc lt lateTrial hc hb

theorem clip_pair (P : Maximum α ι) (a δ : ℝ) (S c b t : ℕ) (ps : 0 < S)
    (pc : 2 ≤ c) (lt : c < b) (side : t = c ∨ b ≤ t)
    (hc : avg P.p (P.polynomial.law.tail c 2) ≤ a)
    (hb : a ≤ avg P.p (P.polynomial.law.tail b 2))
    (hδ : 0 ≤ δ) (cost : P.polynomial.law.eta ≤ δ^2)
    (g : ι → Blocks (P.polynomial.law.eta/4))
    (cover : ∀ j, (g j).Covers (fun i => P.polynomial.law.tail i 2 j) c b t) :
    avg P.p (fun j =>
      let h := fun i => P.polynomial.law.tail i 2 j
      estimate h a S c b t + (g j).gain h c b t) - δ ≤
      ∑ i ∈ range t, reward P a i :=
  blocks_of_mean P a δ c b t lt (by omega) hc hb hδ cost g _
    (mean_estimate P a S c b t ps pc lt side hc hb) cover

end
end RadiusHistory.AuxDebit.Crossing
#print axioms RadiusHistory.AuxDebit.Crossing.clip_pair
