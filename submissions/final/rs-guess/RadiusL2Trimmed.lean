import RadiusL2TrimScore

namespace RadiusL2
open Finset RadiusHistory RadiusHistory.Deletion RadiusCollect
open scoped Classical
noncomputable section

theorem gain_mix (p v l h err d : ℝ) :
    mix p (gain v 0 l h err d) (gain v 1 l h err d) = gain v p l h err d := by
  unfold mix gain band saving
  ring

theorem trim_mix (n : ℕ) (b c r err : ℝ) (l h d : ℕ → ℝ) (y p : ℝ) :
    mix p (trimSite n b c r err l h d y 0) (trimSite n b c r err l h d y 1) =
      trimSite n b c r err l h d y p := by
  unfold trimSite
  have eq (a u v : ℝ) : mix p (a+r*y*u) (a+r*y*v) = a+r*y*mix p u v := by
    unfold mix
    ring
  rw [eq]
  congr 2
  unfold mix
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => gain_mix _ _ _ _ _ _

namespace Selection
variable {α ι : Type} [Fintype ι] [Fintype α] {s : α → Finset ι}
    (P : Selection s target)

theorem trimmed (size : ∀ a, (s a).card = 590)
    (overlap : ∀ a b, a ≠ b → (s a ∩ s b).card ≤ 101) {b c r N : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r) (cap : c+2*b+r ≤ 132)
    (pos : 0 < N) (card : N ≤ P.A.card) (n : ℕ) (base scale : ℝ) (hs : 0 ≤ scale)
    (l h d : ℕ → ℝ) (hl : ∀ i < n, l i ≤ nextHit i P.θ)
    (hh : ∀ i < n, nextHit i P.θ ≤ h i) (hd : ∀ i < n, 0 < d i)
    (bound : ∀ xs : List α, xs.length = n → (∀ a ∈ xs, a ∈ P.A) →
        base + trimPay b c r (retain s xs) ≤ 280) :
    let T := trimSite n b c r (Fintype.card ι/(4*590*N)) l h d
    P.value (score (base-(280+132*590*n.choose 2/N)) scale
      (fun y => T y 0) (fun y => T y 1)) ≤ 0 := by
  intro T
  have a := P.trim_average size hb hc hr cap pos card n base bound
  let G := fun i j => gain (nextHit i (P.y j)) (P.chosen.p j)
    (l i) (h i) (Fintype.card ι/(4*590*N)) (d i)
  have e : (∑ i ∈ range n, avg P.inc (G i)) ≤
      ∑ i ∈ range n, P.labels (fun a =>
        iid P.weights i (fun xs => min (fraction (s:=s) a xs) ratio)) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    exact P.trim size overlap pos card i (hl i hi') (hh i hi') (hd i hi')
  have eq : (∑ j, T (P.y j) (P.chosen.p j)) = (∑ j, starGain b c n (P.y j))
      + r*(590*∑ i ∈ range n, avg P.inc (G i)) := by
    rw [← avg_sum P.inc (range n) G]
    unfold T trimSite
    rw [sum_add_distrib]
    congr 1
    unfold avg
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    unfold inc G
    ring
  rw [P.score_eq size _ _ (fun y => T y 0) (fun y => T y 1) (trim_zero n b c r _ l h d)]
  apply mul_nonpos_of_nonneg_of_nonpos hs
  simp only [T,trim_mix]
  rw [show (∑ j, trimSite n b c r (Fintype.card ι/(4*590*N)) l h d
      (P.y j) (P.chosen.p j)) = _ from eq]
  linarith only [a,mul_le_mul_of_nonneg_left e hr]

end Selection
end
end RadiusL2
#print axioms RadiusL2.Selection.trimmed
