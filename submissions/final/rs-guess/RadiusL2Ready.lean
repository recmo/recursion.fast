import RadiusL2Order

namespace RadiusL2.Frame
open Finset Module RadiusShorten Polynomial
open scoped Classical
noncomputable section

variable {ι F V : Type} [Fintype ι] [Field F] [AddCommGroup V] [Module F V] {t k : ℕ}
    (A : Frame ι t)

variable (V) in
def occurs (k : ℕ) (x : ι → F) : Prop :=
  (∀ a, Set.InjOn x (A.H a)) ∧ ∃ f : Fin t → Fin k → V, A.fits x f

local instance : FiniteDimensional F (degreeLT F k) :=
  Module.Finite.equiv (degreeLTEquiv F k).symm

theorem prepared {d : ℕ} (dim : (∑ j, freedom k A.outgoing j) ≤ d) :
    Prepared k d A.D (A.occurs (F:=F) V k) := by
  intro p possible
  have eq (x : ι → F) (e : ∀ i ∈ A.Dᶜ, x i = p i) (a) (i) (hi : i ∈ A.H a) :
      x i = p i := e i (mem_compl.mpr (disjoint_left.mp (A.dis a) hi))
  refine ⟨Slots F t k,inferInstance,inferInstance,inferInstance,A.space k p,A.eqn k,?_,?_⟩
  · obtain ⟨x,e,inj,_⟩ := possible
    apply le_trans _ dim
    apply A.order
    intro a i hi j hj h
    apply inj a hi hj
    rw [eq x e a i hi,eq x e a j hj,h]
  rintro x e ⟨_,f,h⟩
  exact A.separated (eq x e) h

variable [Fintype F]
theorem rank_test {ρ fee : ℝ} (one : 1 ≤ ρ) (positive : 0 < fee)
    (rate : (Fintype.card F : ℝ) = fee * ρ) {d : ℕ}
    (dim : (∑ j, freedom k A.outgoing j) ≤ d) :
    Under ∅ 0 1 (reward k d A.D (A.occurs (F:=F) V k) ρ fee) :=
  prepared_under (A.prepared dim) one positive rate

theorem interpolation_test {ρ fee : ℝ} (one : 1 ≤ ρ) (positive : 0 < fee)
    (rate : (Fintype.card F : ℝ) = fee * ρ) (S : Finset ι)
    (sub : ∀ j, A.H j ⊆ S) (size : ∀ j, (A.H j).card = k) :
    Under ∅ 0 1 (reward k (S.card-k) A.D (A.occurs (F:=F) V k) ρ fee) :=
  A.rank_test one positive rate (A.interpolate S sub size)

end
end RadiusL2.Frame
#print axioms RadiusL2.Frame.interpolation_test
