import RadiusL2Dimension

namespace RadiusL2
open Finset Module RadiusShorten Polynomial
open scoped Classical
noncomputable section

structure Frame (ι : Type) (t : ℕ) where
  ht : 0 < t
  H : Fin t → Finset ι
  D : Finset ι
  left : ι → Fin t
  right : ι → Fin t
  dis : ∀ a, Disjoint (H a) D

namespace Frame
variable {ι F V : Type} [Field F] [AddCommGroup V] [Module F V] {t k : ℕ}
    (A : Frame ι t)

def first : Fin t := ⟨0,A.ht⟩
abbrev Slots (F : Type) [Field F] (t k : ℕ) := Fin t → degreeLT F k

def space (k : ℕ) (p : ι → F) : Submodule F (Slots F t k) where
  carrier := {w | w A.first = 0 ∧ ∀ a b, ∀ i ∈ A.H a, i ∈ A.H b →
    (w a).val.eval (p i) = (w b).val.eval (p i)}
  zero_mem' := ⟨rfl,fun _ _ _ _ _ => rfl⟩
  add_mem' := by
    rintro u v ⟨hu,eu⟩ ⟨hv,ev⟩
    refine ⟨by simp [hu,hv],fun a b i ha hb => ?_⟩
    simp [eval_add,eu a b i ha hb,ev a b i ha hb]
  smul_mem' := by
    rintro c u ⟨hu,eu⟩
    refine ⟨by simp [hu],fun a b i ha hb => ?_⟩
    simp [eval_smul,eu a b i ha hb]

def eqn (k : ℕ) (i : ι) (z : F) : Slots F t k →ₗ[F] F where
  toFun w := (w (A.left i)).val.eval z - (w (A.right i)).val.eval z
  map_add' u v := by simp [eval_add]; abel
  map_smul' c w := by simp [eval_smul,mul_sub]

def fits (x : ι → F) (f : Fin t → Fin k → V) : Prop :=
  (∀ a b, ∀ i ∈ A.H a, i ∈ A.H b → vectorEval (f a) (x i) = vectorEval (f b) (x i)) ∧
  (∀ i ∈ A.D, f (A.left i) ≠ f (A.right i) ∧
    vectorEval (f (A.left i)) (x i) = vectorEval (f (A.right i)) (x i))

def lift (f : Fin t → Fin k → V) (φ : Dual F V) : Slots F t k :=
  fun a => scalar φ (f a) - scalar φ (f A.first)

theorem lift_mem {x p : ι → F} {f : Fin t → Fin k → V}
    (eq : ∀ a, ∀ i ∈ A.H a, x i = p i) (h : A.fits x f) (φ : Dual F V) :
    A.lift f φ ∈ A.space k p := by
  refine ⟨sub_self _,fun a b i ha hb => ?_⟩
  simp [lift,eval_sub,scalar_eval,← eq a i ha,h.1 a b i ha hb]

theorem separated {x p : ι → F} {f : Fin t → Fin k → V}
    (eq : ∀ a, ∀ i ∈ A.H a, x i = p i) (h : A.fits x f) :
    Separates k (A.space k p) A.D (A.eqn k) x := by
  intro i hi
  obtain ⟨φ,diff⟩ := distinguish (F:=F) (h.2 i hi).1
  let w := A.lift f φ
  let u := w (A.left i) - w (A.right i)
  refine ⟨w,u.val,A.lift_mem eq h φ,fits_deg u,?_,?_,?_⟩
  · intro zero
    have e : u = 0 := Subtype.ext zero
    have ne := sub_eq_zero.mp e
    simp [w,lift,diff] at ne
  · intro z
    simp [eqn,u,eval_sub]
  intro j hj
  simp [eqn,w,lift,eval_sub,scalar_eval,(h.2 j hj).2]

end Frame
end
end RadiusL2
#print axioms RadiusL2.Frame.separated
