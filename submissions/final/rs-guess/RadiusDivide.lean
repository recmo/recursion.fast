import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finset.Card

namespace RadiusShorten
open Polynomial Finset
open scoped Classical
noncomputable section

variable {F ι : Type} [Field F]

def dropSite (a : F) (p : F[X]) := p /ₘ (X - C a)

theorem restore (a : F) (p : F[X]) :
    C (p.eval a) + (X - C a)*dropSite a p = p := by
  rw [← modByMonic_X_sub_C_eq_C_eval]
  exact modByMonic_add_div p _

theorem drop_eval {a z : F} (ne : z ≠ a) (p : F[X]) :
    (dropSite a p).eval z = (p.eval z - p.eval a)/(z-a) := by
  have h := congrArg (Polynomial.eval z) (restore a p)
  rw [eval_add,eval_C,eval_mul,eval_sub,eval_X,eval_C] at h
  rw [eq_div_iff (sub_ne_zero.mpr ne),mul_comm]
  exact eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact h)

theorem drop_inj {a : F} {p q : F[X]} (eq : p.eval a = q.eval a)
    (same : dropSite a p = dropSite a q) : p = q := by
  have h := restore a p
  rw [eq,same,restore] at h
  exact h.symm

theorem drop_degree (a : F) (p : F[X]) :
    (dropSite a p).natDegree = p.natDegree - 1 := by
  rw [dropSite,natDegree_divByMonic p (monic_X_sub_C a),natDegree_X_sub_C]

def Fits (k : ℕ) (p : F[X]) := p = 0 ∨ p.natDegree < k

theorem drop_fits {k : ℕ} {p : F[X]} (a : F) (hp : Fits (k+1) p) :
    Fits k (dropSite a p) := by
  rcases hp with h|h
  · subst p
    left
    simp [dropSite]
  by_cases hk : k = 0
  · left
    by_cases hz : p = 0
    · simp [dropSite,hz]
    rw [dropSite,divByMonic_eq_zero_iff (monic_X_sub_C a),degree_eq_natDegree hz,
      degree_X_sub_C]
    rw [show p.natDegree = 0 by omega]
    simp
  · right
    rw [drop_degree]
    omega

def agrees (x y : ι → F) (I : Finset ι) (p : F[X]) :=
  ∀ i ∈ I, p.eval (x i) = y i

/-- Eliminate a common set of evaluation constraints, preserving all other hits. -/
theorem remove_sites {E : Finset ι} {x : ι → F} (distinct : Set.InjOn x E)
    (I : Finset ι) (sub : I ⊆ E) (y : ι → F) :
    ∃ (z : ι → F) (D : F[X] → F[X]),
      Set.InjOn D {p | agrees x y I p} ∧
      (∀ j p, Fits (j+I.card) p → Fits j (D p)) ∧
      ∀ p, agrees x y I p → ∀ i ∈ E \ I, p.eval (x i) = y i → (D p).eval (x i) = z i := by
  induction I using Finset.induction_on generalizing y with
  | empty => exact ⟨y,id,Function.injective_id.injOn,fun _ _ h => h,fun _ _ _ _ h => h⟩
  | @insert a I out ih =>
    have ha := sub (mem_insert_self a I)
    let y' := fun i => (y i-y a)/(x i-x a)
    obtain ⟨z,D,inj,degree,rest⟩ := ih (Subset.trans (subset_insert _ _) sub) y'
    have one {p : F[X]} (hp : agrees x y (insert a I) p) {i : ι} (hi : i ∈ E)
        (ne : i ≠ a) (hit : p.eval (x i) = y i) :
        (dropSite (x a) p).eval (x i) = y' i := by
      have neq : x i ≠ x a := fun e => ne (distinct hi ha e)
      rw [drop_eval neq,hit,hp a (mem_insert_self _ _)]
    have keep {p : F[X]} (hp : agrees x y (insert a I) p) :
        agrees x y' I (dropSite (x a) p) := by
      intro i hi
      have mem : i ∈ insert a I := mem_insert.mpr (.inr hi)
      exact one hp (sub mem) (fun eq => out (eq ▸ hi)) (hp i mem)
    refine ⟨z,fun p => D (dropSite (x a) p),?_,?_,?_⟩
    · intro p hp q hq eq
      exact drop_inj ((hp a (mem_insert_self _ _)).trans (hq a (mem_insert_self _ _)).symm)
        (inj (keep hp) (keep hq) eq)
    · intro j p h
      rw [card_insert_of_notMem out,← Nat.add_assoc] at h
      exact degree _ _ (drop_fits _ h)
    · intro p hp i hi hit
      obtain ⟨mem,notI⟩ := mem_sdiff.mp hi
      rw [mem_insert,not_or] at notI
      exact rest _ (keep hp) i (mem_sdiff.mpr ⟨mem,notI.2⟩) (one hp mem notI.1 hit)

theorem determine {I : Finset ι} {x y : ι → F} (distinct : Set.InjOn x I)
    {k : ℕ} (size : k ≤ I.card) {p q : F[X]} (hp : Fits k p) (hq : Fits k q)
    (ap : agrees x y I p) (aq : agrees x y I q) : p = q := by
  obtain ⟨_,D,inj,hD,_⟩ := remove_sites distinct I (Subset.refl _) y
  have zero {r : F[X]} (hr : Fits k r) : D r = 0 := by
    have h : Fits (0+I.card) r := hr.imp_right (fun le => by omega)
    exact (hD 0 r h).resolve_right (Nat.not_lt_zero _)
  exact inj ap aq ((zero hp).trans (zero hq).symm)

def hits (x y : ι → F) (E : Finset ι) (p : F[X]) :=
  E.filter (fun i => p.eval (x i) = y i)

/-- Only sites actually used for shortening need distinct evaluation points. -/
def AuxBound (x : ι → F) (E : Finset ι) (j gap bits : ℕ) :=
  ∀ D ⊆ E, Set.InjOn x D → ∀ (z : ι → F) (L : Finset F[X]),
    (∀ p ∈ L, Fits j p ∧ j+gap ≤ (hits x z D p).card) → L.card ≤ 2^bits

theorem list_bound {E I : Finset ι} {x y : ι → F} (distinct : Set.InjOn x E)
    (sub : I ⊆ E) {k j gap bits : ℕ} (size : j+I.card = k)
    (aux : AuxBound x E j gap bits) (L : Finset F[X])
    (valid : ∀ p ∈ L, Fits k p ∧ agrees x y I p ∧ k+gap ≤ (hits x y E p).card) :
    L.card ≤ 2^bits := by
  obtain ⟨z,D,inj,degree,rest⟩ := remove_sites distinct I sub y
  have unique : Set.InjOn D (L : Set F[X]) := inj.mono (fun p hp => (valid p hp).2.1)
  rw [← card_image_iff.mpr unique]
  apply aux E (Subset.refl _) distinct z
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  obtain ⟨small,allI,many⟩ := valid p hp
  refine ⟨degree j p (size.symm ▸ small),?_⟩
  have inside : I ⊆ hits x y E p := fun i hi => mem_filter.mpr ⟨sub hi,allI i hi⟩
  have kept : hits x y E p \ I ⊆ hits x z E (D p) := by
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    obtain ⟨e,hit⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨e,rest p allI i (mem_sdiff.mpr ⟨e,b⟩) hit⟩
  have count := card_sdiff_add_card_eq_card inside
  have le := card_le_card kept
  omega
end
end RadiusShorten
#print axioms RadiusShorten.determine
#print axioms RadiusShorten.list_bound
