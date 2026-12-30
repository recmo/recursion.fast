import RadiusL2Tail

namespace RadiusL2.Selection
open scoped Classical
open Finset RadiusHistory RadiusHistory.Deletion RadiusCollect
noncomputable section

variable {α ι : Type} [Fintype ι] [Fintype α] {s : α → Finset ι}
    (P : Selection s target)

def fraction (u : α) (xs : List α) := (∑ j ∈ s u, late s j 2 xs)/590

theorem trim (size : ∀ a, (s a).card = 590)
    (overlap : ∀ a b, a ≠ b → (s a ∩ s b).card ≤ 101)
    {N : ℝ} (pos : 0 < N) (card : N ≤ P.A.card)
    (n : ℕ) {l h d : ℝ} (hl : l ≤ nextHit n P.θ) (hh : nextHit n P.θ ≤ h)
    (hd : 0 < d) :
    avg P.inc (fun j => gain (nextHit n (P.y j)) (P.chosen.p j)
      l h (Fintype.card ι/(4*590*N)) d) ≤
    P.labels (fun u => iid P.weights n (fun xs => min (fraction (s:=s) u xs) ratio)) := by
  let S := sample P.weights_nn P.weights_mass n
  let f := fun j i => late s j 2 (S.path i)
  let v := fun j => nextHit n (P.y j)
  let F := fun u i => fraction (s:=s) u (S.path i)
  have tail (j : ι) : chance s P.weights n j 2 = v j := by
    rw [tail_eq s P.weights_mass,tail_two,P.freq_eq]
  have first (j : ι) : avg S.weights (f j) = v j :=
    (S.law (late s j 2)).trans (tail j)
  have box (j : ι) : v j ∈ Set.Icc (0:ℝ) 1 :=
    tail j ▸ chance_range P.weights_nn P.weights_mass s n j 2
  have pair (u : α) (hu : u ∈ P.A) (i : ι) (hi : i ∈ s u) (j : ι) (hj : j ∈ s u) :
      2*avg S.weights (fun a => f i a*f j a) ≤
        budget (P.y i) (P.y j) (P.q i j) (v i) (v j) := by
    have e := covariance s P.weights_nn P.weights_mass i j (P.freq_eq i) (P.freq_eq j)
      (show avg P.weights (fun a => flag s i a*flag s j a) = P.q i j from P.uniform _)
      (P.present u hu i hi) (P.present u hu j hj) n 2 2
    rw [tail,tail,← S.law] at e
    exact e
  have theta := P.cutoff
  have up : nextHit n P.θ ≤ 1 := by
    have b := next_le n (show P.θ ∈ Set.Icc (0:ℝ) 1 from ⟨theta.1.le,theta.2⟩)
    exact b.1.trans b.2
  have result := P.clip size S.nn S.mass F v (nextHit n P.θ) l h
    (Fintype.card ι/(4*590*N)) hl hh up (fun j => (box j).2)
    (fun j h => next_mono n theta.1.le h (P.freq j).2)
    (fun j h => next_mono n (P.freq j).1 h theta.2)
    (by
      intro u _
      unfold F fraction RadiusL2.count
      rw [avg_div,avg_sum S.weights (s u) f]
      simp only [first])
    (P.variance pos card size overlap v box _
      (fun u hu => second S.mass (s u) f v P.y P.q P.symm first (pair u hu))) hd
  apply result.trans
  apply le_of_eq
  apply congrArg P.labels
  funext u
  exact S.law (fun xs => min (fraction (s:=s) u xs) ratio)

end
end RadiusL2.Selection
#print axioms RadiusL2.Selection.trim
