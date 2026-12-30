import RadiusDraw

namespace RadiusShorten
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F A ι W : Type} [Field F] [AddCommGroup A] [Module F A]
  [AddCommGroup W] [Module F W] [Fintype W] [Fintype A] {k : ℕ}

def leftDraw (E : Finset ι) (k t d r : ℕ) (a : Aux) :=
  takeMask E ((r:ℝ)/d*ratioGain k t a.j k) (by unfold ratioGain; positivity)
    k (completeDraw E)

def Evaluation.rightDraw (e : Evaluation F A W ι k) (E : Finset ι)
    (t d r : ℕ) (a : Aux) :=
  takeMask E ((r:ℝ)/d*ratioGain k t a.j (k-a.j)) (by unfold ratioGain; positivity)
    (k-a.j) (fun I => paddedDraw E (e.pool E a.gap I)
      (fun z => hits e.x (e.table z) E) a.bits)

def Evaluation.sampler (e : Evaluation F A W ι k) (E : Finset ι)
    (rows : List Aux) (slots : 1+2*rows.length ≤ 64) (t d r : ℕ) :=
  mixDraw rows slots (ordinaryDraw E ((r:ℝ)/d) (by positivity))
    (leftDraw E k t d r) (e.rightDraw E t d r)

variable (old : ι → A →ₗ[F] degreeLT F k)

omit [Fintype A] in
theorem table_local {E : Finset ι} {x y : ι → F} (same : ∀ i ∈ E, x i = y i)
    (a : A) (p : F[X]) :
    hits (slot old x).x ((slot old x).table a) E p = hits (slot old y).x ((slot old y).table a) E p := by
  apply filter_congr
  intro i hi
  change p.eval (x i) = (old i a).val.eval (x i) ↔ p.eval (y i) = (old i a).val.eval (y i)
  rw [same i hi]

variable [Fintype F]
local instance : Fintype (degreeLT F k) :=
  Fintype.ofEquiv (Fin k → F) (degreeLTEquiv F k).symm.toEquiv

theorem pool_local {E : Finset ι} {x y : ι → F} (same : ∀ i ∈ E, x i = y i)
    {I : Finset ι} (sub : I ⊆ E) (g : ℕ) :
    (slot old x).pool E g I = (slot old y).pool E g I := by
  funext a
  unfold Evaluation.pool candidates
  apply filter_congr
  intro p _
  rw [table_local old same]
  apply and_congr_left
  intro _
  unfold agrees
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  change p.eval (x i) = (old i a).val.eval (x i) ↔ p.eval (y i) = (old i a).val.eval (y i)
  rw [same i (sub hi)]

theorem takeMask_congr {E : Finset ι} {o : ℝ} {ho : 0 ≤ o} {c : ℕ}
    {f g : Finset ι → Draw E} (h : ∀ I ⊆ E, f I = g I) :
    takeMask E o ho c f = takeMask E o ho c g := by
  unfold takeMask bindDraw
  congr 1
  funext J
  apply sum_congr rfl
  intro I hI
  rw [h I (mem_powersetCard.mp hI).1]

theorem right_local {E : Finset ι} {x y : ι → F} (same : ∀ i ∈ E, x i = y i)
    (t d r : ℕ) (a : Aux) :
    (slot old x).rightDraw E t d r a = (slot old y).rightDraw E t d r a := by
  have eq : (fun z => hits (slot old x).x ((slot old x).table z) E) =
      fun z => hits (slot old y).x ((slot old y).table z) E :=
    funext fun z => funext (table_local old same z)
  unfold Evaluation.rightDraw
  apply takeMask_congr
  intro I sub
  rw [pool_local old same sub,eq]

def law (E : Finset ι) (rows : List Aux) (slots : 1+2*rows.length ≤ 64)
    (t d r : ℕ) : Law F ι E where
  weight x := ((slot old x).sampler E rows slots t d r).wt
  pos x := ((slot old x).sampler E rows slots t d r).pos
  budget x := ((slot old x).sampler E rows slots t d r).budget
  past x y same J := by
    unfold Evaluation.sampler
    rw [show (slot old x).rightDraw E t d r = (slot old y).rightDraw E t d r from
      funext (right_local old same t d r)]

end
end RadiusShorten
#print axioms RadiusShorten.law
