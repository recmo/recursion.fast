import RadiusBranch
import RadiusDivide

namespace RadiusShorten
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F A W ι : Type} [Field F] [AddCommGroup W] [Module F W]
  [AddCommGroup A] [Module F A]

def candidates [Fintype W] (poly : W → F[X]) (x y : ι → F) (E I : Finset ι)
    (k gap : ℕ) :=
  (univ.image poly).filter (fun p => agrees x y I p ∧ k+gap ≤ (hits x y E p).card)

structure Evaluation (F A W ι : Type) [Field F] [AddCommGroup W] [Module F W]
    [AddCommGroup A] [Module F A] (k : ℕ) where
  old : W →ₗ[F] A
  poly : W → F[X]
  joint : ∀ u v, old u = old v → poly u = poly v → u = v
  fits : ∀ v, Fits k (poly v)
  x : ι → F
  table : A → ι → F
  eqn : ι → W →ₗ[F] F
  atSite : ∀ i w, eqn i w = 0 ↔ (poly w).eval (x i) = table (old w) i

variable {k : ℕ} (e : Evaluation F A W ι k)

def Evaluation.proj (I : Finset ι) := e.old.comp (solutions e.eqn I).subtype

theorem Evaluation.on_sites (I : Finset ι) (v : solutions e.eqn I) :
    agrees e.x (e.table (e.proj I v)) I (e.poly v) :=
  fun i hi => (e.atSite i v).mp ((mem_solutions e.eqn I v).mp v.property i hi)

theorem Evaluation.unique {I : Finset ι} (distinct : Set.InjOn e.x I)
    (size : k ≤ I.card) : Function.Injective (e.proj I) := by
  intro u v same
  have a := e.on_sites I u
  rw [same] at a
  exact Subtype.ext (e.joint u v same
    (determine distinct size (e.fits u) (e.fits v) a (e.on_sites I v)))

variable [Fintype W]

def Evaluation.pool (E : Finset ι) (g : ℕ) (I : Finset ι) (a : A) :=
  candidates e.poly e.x (e.table a) E I k g

theorem Evaluation.listed {I H E : Finset ι} {g : ℕ} (sub : I ⊆ H) (sites : H ⊆ E)
    (many : k+g ≤ H.card) (v : solutions e.eqn H) :
    e.poly v ∈ e.pool E g I (e.proj H v) := by
  have hit := e.on_sites H v
  have allH : H ⊆ hits e.x (e.table (e.proj H v)) E (e.poly v) :=
    fun i hi => mem_filter.mpr ⟨sites hi,hit i hi⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨v.val,mem_univ _,rfl⟩,
    fun i hi => hit i (sub hi),le_trans many (card_le_card allH)⟩

theorem Evaluation.cap {I E : Finset ι} {row : Aux} (sub : I ⊆ E)
    (distinct : Set.InjOn e.x E) (size : row.j + I.card = k)
    (aux : AuxBound e.x E row.j row.gap row.bits) (a : A) :
    (e.pool E row.gap I a).card ≤ 2^row.bits := by
  apply list_bound (y := e.table a) distinct sub size aux
  intro p hp
  obtain ⟨mem,valid⟩ := mem_filter.mp hp
  obtain ⟨w,_,rfl⟩ := mem_image.mp mem
  exact ⟨e.fits w,valid⟩

variable [Fintype F] [Fintype A] [FiniteDimensional F W] [FiniteDimensional F A]

def Evaluation.extra (H : Finset ι) :=
  finrank F A - finrank F (solutions e.eqn H)

def Evaluation.leftMass (E H : Finset ι) (t d r : ℕ) (row : Aux) :=
  let l := mask ((r:ℝ)/d*ratioGain k t row.j k) k E.card
  ∑ I ∈ H.powersetCard k, basisTotal e.eqn E H I l

def Evaluation.rightMass (E H : Finset ι) (t d r : ℕ) (row : Aux) :=
  let s := mask ((r:ℝ)/d*ratioGain k t row.j (k-row.j)) (k-row.j) E.card
  ∑ I ∈ H.powersetCard (k-row.j),
    pathMass s row.bits (winning e.eqn H (e.pool E row.gap I)
      (fun a => hits e.x (e.table a) E) row.bits)

theorem Evaluation.paid {H E : Finset ι} [Fintype (solutions e.eqn H)]
    (sites : H ⊆ E) (small : E.card ≤ 12582912)
    (distinct : Set.InjOn e.x E) (fieldSize : Fintype.card F = 2^64)
    {t d r : ℕ} {q : ℝ} {row : Aux}
    (hr : 0 < r) (hd : 0 < d) (hj : row.j < k) (hq : 0 ≤ q)
    (many : k+row.gap ≤ H.card) (aux : AuxBound e.x E row.j row.gap row.bits) :
    best H k t d r (e.extra H) E.card q row * mask ((r:ℝ)/d) k E.card ≤
      max (e.leftMass E H t d r row) (2*e.rightMass E H t d r row) * q^(e.extra H) := by
  have unique (I : Finset ι) (sub : I ⊆ H) (size : k ≤ I.card) :=
    e.unique (distinct.mono (show (I : Set ι) ⊆ E from fun _ hi => sites (sub hi))) size
  have size : k ≤ H.card := by omega
  have le := LinearMap.finrank_le_finrank_of_injective (unique H (Subset.refl _) size)
  have dim : finrank F A = finrank F (solutions e.eqn H) + e.extra H :=
    (Nat.add_sub_of_le le).symm
  apply branches e.eqn sites small hr hd hj hq fieldSize dim e.proj unique size
    (fun _ v => e.poly v) (e.pool E row.gap) (fun _ a => hits e.x (e.table a) E)
  · intro I sub _ v
    exact e.listed sub sites many v
  · intro I sub card v
    exact e.cap (Subset.trans sub sites) distinct (by omega) aux _
  · intro I _ _ v
    apply Finset.ext
    intro i
    simp only [hits,mem_filter,e.atSite]
    rfl

theorem pay_scale {a b z : ℝ} {u amount loss : ℕ} (ha : 0 ≤ a) (hz : 0 ≤ z)
    (price : (2:ℝ)^amount ≤ a^u * 2^loss) (paid : a*z ≤ b) :
    (2:ℝ)^amount * z^u ≤ b^u * 2^loss := by
  apply le_trans (mul_le_mul_of_nonneg_right price (pow_nonneg hz _))
  rw [mul_right_comm,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg ha hz) paid _) (by positivity)

def Evaluation.Sufficient (H E : Finset ι) (rows : List Aux)
    (t d r Wd beta loss x : ℕ) : Prop :=
    let ref := mask ((r:ℝ)/d) k E.card
    let amount := (2:ℝ)^(beta*x)*ref^U
    amount ≤ ((H.powersetCard k).card * ref)^U * 2^(loss*U) ∨
    ∃ row ∈ rows, amount ≤
      (max (e.leftMass E H t d r row) (2*e.rightMass E H t d r row) *
        ((2:ℝ)^64/Wd)^(e.extra H))^U * 2^(loss*U)

theorem Evaluation.rule {H E : Finset ι} [Fintype (solutions e.eqn H)]
    (sites : H ⊆ E) (small : E.card ≤ 12582912)
    (distinct : Set.InjOn e.x E) (fieldSize : Fintype.card F = 2^64)
    {t d r Wd beta loss x : ℕ} {p : Params}
    (deg : p.k = k) (size : H.card = k+x) (ht : t ≤ U)
    (hr : 0 < r) (hd : 0 < d) (hw : 0 < Wd)
    (rank : RadiusLog.Bound U (2^64) Wd (15*U+49*t))
    (ok : ExactCredit p t loss beta d r x)
    (bounds : ∀ row ∈ p.rows, AuxBound e.x E row.j row.gap row.bits) :
    e.Sufficient H E p.rows t d r Wd beta loss x := by
  subst k
  unfold Sufficient
  intro ref amount
  have hz : 0 ≤ ref := by unfold ref mask; positivity
  rcases local_credit H size ht hr hd hw rank ok (e.extra H) E.card with
    price | ⟨row,mem,_,hj,gap,price⟩
  · exact .inl (pay_scale (by positivity) hz price le_rfl)
  · refine .inr ⟨row,mem,?_⟩
    have pay := e.paid (t := t) sites small distinct fieldSize hr hd hj
      (by positivity : 0 ≤ (2:ℝ)^64/Wd) (by omega) (bounds row mem)
    apply pay_scale _ hz price pay
    unfold best earned leftFactor rightFactor ratioGain
    dsimp only
    positivity

end
end RadiusShorten
#print axioms RadiusShorten.Evaluation.rule
