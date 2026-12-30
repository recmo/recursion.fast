import RadiusReward
import RadiusGroup

namespace RadiusHistory.Deletion
open Finset RadiusChord
noncomputable section

variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] (P : Maximum α ι)

/-- Slopes may vary with the suffix length, including in sign. -/
theorem priced (index : κ → ℕ) (r : ℕ) (k : ℝ) (b : κ → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (g : ι → ℝ)
    (bound : avg P.p g ≤ ∑ i, P.polynomial.law.draws (index i) (Law.threshold r)
      (fun f => avg P.w (fun a => min (P.fraction f a) (k/P.m)))) :
    avg P.p (fun j => P.m * ((∑ i, b i * P.polynomial.law.tail (index i) r j) + c*g j)) ≤
      ∑ i, reward P (index i) r k (b i) c := by
  have add (f h : ι → ℝ) : avg P.p (fun j => f j + h j) = avg P.p f + avg P.p h := by
    simp only [avg,mul_add,sum_add_distrib]
  simp only [reward,← mul_sum,sum_add_distrib,Law.avg_mul,add]
  rw [← sum_avg P.p (fun i j => b i * P.polynomial.law.tail (index i) r j)]
  simp_rw [Law.avg_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left bound hc))
    (Nat.cast_nonneg P.m)

/-- Apply either threshold of the certified clipping table to a group. -/
theorem priced_group {s : Shape} {rows : List Row} (valid : ValidChoice s rows P)
    (size : P.m = s.m) (shape : ℤ) (index : κ → ℕ) (r : ℕ)
    (b : κ → ℝ) (c : ℝ) (hc : 0 ≤ c) (m p n : ι → ℝ)
    (mean : ∀ j, ∑ i, P.polynomial.law.tail (index i) r j = Fintype.card κ * m j)
    (hp : avg P.p p ≤ 0) (hn : avg P.p n ≤ 0) (z : ℝ) :
    let L := P.polynomial.law
    let u := fun i => L.tail (index i) r
    let q := choosePoly rows ((s.k:ℝ)/s.m) ((s.eta:ℝ)/1000) shape
    let g := fun j => Fintype.card κ * (q.c+q.h*z^2) +
      (q.b-2*q.h*z) * (∑ i, u i j) - q.h *
        (Fintype.card κ * (correction (m j) z (p j) (n j))^2 +
         (∑ i, (u i j-m j)^2) + L.eta * ∑ i, L.price j * spread (u i j))
    avg P.p (fun j => P.m * ((∑ i, b i * u i j) + c*g j)) ≤
      ∑ i, reward P (index i) r s.k (b i) c := by
  intro L u q g
  apply priced P index r s.k b c hc g
  rw [size]
  exact grouped P.pmass P.ppos u (fun i j => L.price j * spread (u i j)) m p n
    mean hp hn z L.eta q (valid (fun _ => 0) (by simp) shape).1 _
    (fun i => valid.history shape (index i) r)

end
end RadiusHistory.Deletion
#print axioms RadiusHistory.Deletion.priced_group
