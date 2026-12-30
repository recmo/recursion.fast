import RadiusGroupPerturb

namespace RadiusCollect
open RadiusHistory RadiusChord Finset
noncomputable section

/-- Outward bounds at an endpoint, including the perturbation. -/
structure Projection where
  low : ℝ
  high : ℝ
  variation : ℝ
  history : ℝ

variable {κ : Type} [Fintype κ] {l h t : ℝ}

def Projection.Valid (p : Projection) (u : κ → ℝ) :=
  p.low ≤ ∑ i, u i ∧ ∑ i, u i ≤ p.high ∧ scatter u ≤ p.variation

theorem End.valid {u : κ → ℝ} {X Y B D : ℝ} (e : End u X Y B D)
    (size : 0 < Fintype.card κ) (p : Projection)
    (lo : p.low ≤ B) (hi : D ≤ p.high)
    (v : (Fintype.card κ*Y-B)*(D-Fintype.card κ*X)/Fintype.card κ ≤ p.variation) :
    p.Valid u :=
  ⟨lo.trans e.lower,e.upper.trans hi,(scatter_le u e.inside e.lower e.upper size).trans v⟩

def Projection.debit (p : Projection) (eta : ℝ) := p.variation + eta*p.history

structure Encloses (a b : Projection) (t eta price : ℝ) (u : κ → ℝ) : Prop where
  low : mix t a.low b.low ≤ ∑ i, u i
  high : ∑ i, u i ≤ mix t a.high b.high
  var : variance u eta price ≤ mix t (a.debit eta) (b.debit eta)

theorem project (w : Window l h t) (u : κ → ℝ → ℝ) (a b : Projection)
    (left : a.Valid (shifted u l h t l)) (right : b.Valid (shifted u l h t h))
    {eta price : ℝ} (he : 0 ≤ eta)
    (hist : ∑ i, price * spread (u i (mix t l h)) ≤ mix t a.history b.history) :
    Encloses a b t eta price (fun i => u i (mix t l h)) := by
  have eq : ∑ i, u i (mix t l h) =
      mix t (∑ i, shifted u l h t l i) (∑ i, shifted u l h t h i) := by
    simp only [shift_eq (l:=l) (h:=h) (t:=t) u]
    simp only [mix,sum_add_distrib,← mul_sum]
  constructor
  · rw [eq]
    exact blend_mono w.lo w.hi left.1 right.1
  · rw [eq]
    exact blend_mono w.lo w.hi left.2.1 right.2.1
  · exact variance_bound w.lo w.hi _ _ _ (shift_eq u) he left.2.2 right.2.2 hist

end
end RadiusCollect
#print axioms RadiusCollect.project
