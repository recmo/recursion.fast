import RadiusRun

namespace RadiusL2
open Finset Module RadiusShorten Polynomial
open scoped Classical
noncomputable section

variable {ι F W : Type} [Fintype ι] [Field F] [Fintype F]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]

def factor (F : Type) [Fintype F] (k : ℕ) (fee : ℝ) :=
  Fintype.card F / ((k:ℝ)+fee)

def indicator (event : (ι → F) → Prop) (x : ι → F) : ℝ := if event x then 1 else 0

/-- Each pair can use its own separating assignment. All assignments
must satisfy every equation of the description. -/
def Separates (k : ℕ) (S : Submodule F W) (D : Finset ι)
    (row : ι → F → W →ₗ[F] F) (x : ι → F) :=
  ∀ i ∈ D, ∃ (w : W) (f : F[X]), w ∈ S ∧ Fits k f ∧ f ≠ 0 ∧
    (∀ z, row i z w = f.eval z) ∧ ∀ j ∈ D, row j (x j) w = 0

theorem fresh {k : ℕ} {ρ fee : ℝ} (one : 1 ≤ ρ) (positive : 0 < fee)
    (rate : (Fintype.card F : ℝ) = fee * ρ)
    (event : (ι → F) → Prop) (row : ι → F → W →ₗ[F] F)
    (D seen : Finset ι) (p : ι → F) (S : Submodule F W)
    (dis : Disjoint D seen)
    (witness : ∀ x, (∀ j ∈ seen, x j = p j) → event x → Separates k S D row x) :
    Under seen p (ρ ^ finrank F S)
      (fun x => factor F k fee ^ D.card * indicator event x) := by
  induction D using Finset.induction_on generalizing seen p S with
  | empty =>
    apply Under.terminal
    intro x
    simp only [card_empty,pow_zero,one_mul,indicator]
    split
    · exact one_le_pow₀ one
    exact (zero_le_one.trans (one_le_pow₀ one))
  | @insert i D hi ih =>
    rw [disjoint_insert_left] at dis
    by_cases h : ∃ x, (∀ j ∈ seen, x j = p j) ∧ event x
    · obtain ⟨x,hx,good⟩ := h
      obtain ⟨w,f,mem,fits,nz,eval,_⟩ := witness x hx good i (mem_insert_self _ _)
      simp only [card_insert_of_notMem hi,pow_succ',mul_assoc]
      apply Under.test dis.1 S (row i) w mem f fits nz eval one positive rate
        (fun _ x => factor F k fee ^ D.card * indicator event x)
      intro z
      apply ih _ _ _ (disjoint_insert_right.mpr ⟨hi,dis.2⟩)
      intro y hy ok j hj
      have old (u) (hu : u ∈ seen) : y u = p u := by
        have ne : u ≠ i := fun e => dis.1 (e ▸ hu)
        rw [hy u (mem_insert_of_mem hu),Function.update_of_ne ne]
      obtain ⟨v,g,hv,hg,nzg,rep,rows⟩ := witness y old ok j (mem_insert_of_mem hj)
      refine ⟨v,g,⟨hv,?_⟩,hg,nzg,rep,fun u hu => rows u (mem_insert_of_mem hu)⟩
      have eq : y i = z := by simpa using hy i (mem_insert_self _ _)
      exact LinearMap.mem_ker.mpr (eq ▸ rows i (mem_insert_self _ _))
    apply Under.terminal
    intro x
    have no : ¬ event (paste seen p x) := fun he =>
      h ⟨_,fun j hj => by simp [paste,hj],he⟩
    rw [indicator,ite_eq_right no,mul_zero]
    exact zero_le_one.trans (one_le_pow₀ one)

end
end RadiusL2
#print axioms RadiusL2.fresh
