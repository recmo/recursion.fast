import RadiusExposure
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul

namespace RadiusShorten
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {k : ℕ}

def vectorEval (a : Fin k → V) (x : F) := ∑ i, x^i.val • a i

def scalar (φ : Dual F V) (a : Fin k → V) : degreeLT F k :=
  (degreeLTEquiv F k).symm fun i => φ (a i)

theorem scalar_eval (φ : Dual F V) (a : Fin k → V) (x : F) :
    (scalar φ a).val.eval x = φ (vectorEval a x) := by
  rw [eval_eq_sum_degreeLTEquiv (scalar φ a).property,vectorEval,map_sum]
  apply sum_congr rfl
  intro i _
  change degreeLTEquiv F k (scalar φ a) i * _ = _
  rw [scalar,LinearEquiv.apply_symm_apply,map_smul,smul_eq_mul,mul_comm]

theorem distinguish {a b : Fin k → V} (ne : a ≠ b) :
    ∃ φ : Dual F V, scalar φ a ≠ scalar φ b := by
  obtain ⟨i,diff⟩ := Function.ne_iff.mp ne
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero F (sub_ne_zero.mpr diff)
  refine ⟨φ,fun eq => hφ ?_⟩
  have h := congrFun (congrArg (degreeLTEquiv F k) eq) i
  simp only [scalar,LinearEquiv.apply_symm_apply] at h
  rw [map_sub,h,sub_self]

theorem fits_deg (a : degreeLT F k) : Fits k a.val := by
  by_cases h : a.val = 0
  · exact .inl h
  exact .inr ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp a.property))

variable {A ι : Type} [AddCommGroup A] [Module F A]

def row (old : A →ₗ[F] degreeLT F k) (x : F) : (A × degreeLT F k) →ₗ[F] F where
  toFun w := w.2.val.eval x - (old w.1).val.eval x
  map_add' u v := by simp [eval_add]; abel
  map_smul' c w := by simp [eval_smul, mul_sub]

def slot (old : ι → A →ₗ[F] degreeLT F k) (x : ι → F) :
    Evaluation F A (A × degreeLT F k) ι k where
  old := LinearMap.fst _ _ _
  poly w := w.2.val
  joint _ _ ha hb := Prod.ext ha (Subtype.ext hb)
  fits v := fits_deg v.2
  x := x
  table a i := (old i a).val.eval (x i)
  eqn i := row (old i) (x i)
  atSite _ _ := sub_eq_zero

def liftSlot (liftOld : Dual F V → A) (a : Fin k → V) (φ : Dual F V) :
    A × degreeLT F k := (liftOld φ,scalar φ a)

theorem lift_eq (liftOld : Dual F V → A) (old : A →ₗ[F] degreeLT F k)
    {a b : Fin k → V} (rep : ∀ φ, old (liftOld φ) = scalar φ b)
    {x : F} (hit : vectorEval a x = vectorEval b x) (φ : Dual F V) :
    row old x (liftSlot liftOld a φ) = 0 := by
  change (scalar φ a).val.eval x - (old (liftOld φ)).val.eval x = 0
  rw [rep,scalar_eval,scalar_eval,hit,sub_self]

def testable (S : Submodule F (A × degreeLT F k)) (old : A →ₗ[F] degreeLT F k) :=
  ∃ w ∈ S, w.2 ≠ old w.1

theorem survives (liftOld : Dual F V → A) (old : A →ₗ[F] degreeLT F k)
    {a b : Fin k → V} (ne : a ≠ b) (rep : ∀ φ, old (liftOld φ) = scalar φ b)
    {S : Submodule F (A × degreeLT F k)} (live : ∀ φ, liftSlot liftOld a φ ∈ S) :
    testable S old := by
  obtain ⟨φ,diff⟩ := distinguish (F := F) ne
  exact ⟨_,live φ,by change scalar φ a ≠ old (liftOld φ); rw [rep]; exact diff⟩

theorem preserve (liftOld : Dual F V → A) (old : A →ₗ[F] degreeLT F k)
    {a b : Fin k → V} (rep : ∀ φ, old (liftOld φ) = scalar φ b)
    {x : F} (hit : vectorEval a x = vectorEval b x)
    {S : Submodule F (A × degreeLT F k)} (live : ∀ φ, liftSlot liftOld a φ ∈ S) :
    ∀ φ, liftSlot liftOld a φ ∈ restrictAt S (row old) x :=
  fun φ => Submodule.mem_inf.mpr ⟨live φ,lift_eq liftOld old rep hit φ⟩

variable [Fintype F] [Fintype ι] [FiniteDimensional F A]

local instance : FiniteDimensional F (degreeLT F k) :=
  Module.Finite.equiv (degreeLTEquiv F k).symm

theorem Under.pair {seen : Finset ι} {past : ι → F} {i : ι} (fresh : i ∉ seen)
    (S : Submodule F (A × degreeLT F k)) (old : A →ₗ[F] degreeLT F k)
    {ρ fee : ℝ} (one : 1 ≤ ρ) (positive : 0 < fee)
    (rate : (Fintype.card F : ℝ) = fee * ρ)
    (child : F → (ι → F) → ℝ)
    (ok : ∀ z, Under (insert i seen) (Function.update past i z)
      (ρ ^ finrank F (restrictAt S (row old) z)) (child z)) :
    Under seen past (ρ ^ finrank F S)
      (fun x => if testable S old then Fintype.card F / ((k:ℝ)+fee) * child (x i) x else 0) := by
  by_cases h : testable S old
  · simp only [ite_eq_left h]
    obtain ⟨w,mem,ne⟩ := h
    let p : degreeLT F k := w.2 - old w.1
    have nz : p.val ≠ 0 := sub_ne_zero.mpr (fun eq => ne (Subtype.ext eq))
    apply Under.test fresh S (row old) w mem p.val (fits_deg p) nz _ one positive rate _ ok
    intro z
    exact (eval_sub _ _ _).symm
  · simp only [ite_eq_right h]
    have pos : 0 < ρ := lt_of_lt_of_le zero_lt_one one
    exact Under.terminal fun _ => by positivity

end
end RadiusShorten
#print axioms RadiusShorten.Under.pair
#print axioms RadiusShorten.survives
