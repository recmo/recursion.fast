import RadiusBasis

namespace RadiusShorten
open Finset Module
open scoped Classical
noncomputable section

variable {F W ι : Type} [Field F] [AddCommGroup W] [Module F W]
variable (f : ι → W →ₗ[F] F)

def basisTotal (E H I : Finset ι) (q : ℝ) :=
  ∑ J ∈ (E \ I).powerset.filter (fun J => solutions f (I ∪ J) = solutions f H),
    q * extensionMass J.card (E \ (I ∪ J)).card

variable {A P : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
variable [FiniteDimensional F W]

theorem basis_total {I H E : Finset ι} (sub : I ⊆ H) (sites : H ⊆ E)
    (small : E.card ≤ 12582912)
    (proj : solutions f I →ₗ[F] A) (inj : Function.Injective proj)
    {delta : ℕ} (dim : finrank F A = finrank F (solutions f H) + delta)
    {q : ℝ} (hq : 0 ≤ q) :
    q / (2^555 * ((2:ℝ)^15)^delta) ≤ basisTotal f E H I q := by
  obtain ⟨J,_,valid,eq,price⟩ := basis_path f sub sites small proj inj dim hq
  apply le_trans price
  unfold basisTotal
  apply single_le_sum _ (mem_filter.mpr ⟨mem_powerset.mpr valid,eq⟩)
  intro K _
  unfold extensionMass
  have : (0:ℝ) ≤ 1-1/2^15 := by norm_num
  positivity

variable [Fintype F] [Fintype A]

def winning (H : Finset ι) (list : A → Finset P) (matchesAt : A → P → Finset ι)
    (b : ℕ) : Finset (A × Fin (2^b)) :=
  univ.filter fun z => ∃ p, draw b (list z.1) z.2 = some p ∧
    solutions f (matchesAt z.1 p) = solutions f H

omit [FiniteDimensional F W] [FiniteDimensional F A] in
theorem short_total {H E : Finset ι} [Fintype (solutions f H)]
    (sites : H ⊆ E) (small : 2*E.card ≤ Fintype.card F)
    (project : solutions f H → A) (target : solutions f H → P)
    (list : A → Finset P) (matchesAt : A → P → Finset ι)
    (b delta : ℕ) (fieldSize : Fintype.card F = 2^64)
    (dim : finrank F A = finrank F (solutions f H) + delta)
    (inj : Function.Injective project)
    (listed : ∀ v, target v ∈ list (project v))
    (cap : ∀ v, (list (project v)).card ≤ 2^b)
    (correct : ∀ v, matchesAt (project v) (target v) =
      E.filter (fun i => f i v.val = 0))
    {q : ℝ} (hq : 0 ≤ q) :
    q / (2^b * ((2:ℝ)^64)^delta) ≤
      2 * pathMass q b (winning f H list matchesAt b) := by
  let g := fun i => (f i).comp (solutions f H).subtype
  have sub : success (clean E g) project target list b ⊆ winning f H list matchesAt b := by
    intro z hz
    obtain ⟨v,hv,hproj,hdraw⟩ := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _,target v,hdraw,?_⟩
    rw [← hproj,correct]
    exact clean_kernel f sites v hv
  apply le_trans (short_path E g project target list b delta fieldSize small dim inj
    (fun v _ => listed v) (fun v _ => cap v) hq)
  unfold pathMass
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub)) hq)
      (by positivity)) (by positivity)

/-- The mask choice, extension and padded draw are all charged before exposing
the next fresh site. The bound counts only paths preserving the full kernel. -/
theorem branches {H E : Finset ι} [Fintype (solutions f H)]
    (sites : H ⊆ E) (small : E.card ≤ 12582912)
    {k t d r delta : ℕ} {q : ℝ} {row : Aux}
    (hr : 0 < r) (hd : 0 < d) (hj : row.j < k) (hq : 0 ≤ q)
    (fieldSize : Fintype.card F = 2^64)
    (dim : finrank F A = finrank F (solutions f H) + delta)
    (proj : ∀ I : Finset ι, solutions f I →ₗ[F] A)
    (unique : ∀ I ⊆ H, k ≤ I.card → Function.Injective (proj I))
    (size : k ≤ H.card)
    (target : Finset ι → solutions f H → P)
    (list : Finset ι → A → Finset P) (matchesAt : Finset ι → A → P → Finset ι)
    (listed : ∀ I ⊆ H, I.card = k-row.j → ∀ v, target I v ∈ list I (proj H v))
    (cap : ∀ I ⊆ H, I.card = k-row.j → ∀ v, (list I (proj H v)).card ≤ 2^row.bits)
    (correct : ∀ I ⊆ H, I.card = k-row.j → ∀ v,
      matchesAt I (proj H v) (target I v) = E.filter (fun i => f i v.val = 0)) :
    let l := mask ((r:ℝ)/d*ratioGain k t row.j k) k E.card
    let s := mask ((r:ℝ)/d*ratioGain k t row.j (k-row.j)) (k-row.j) E.card
    let left := ∑ I ∈ H.powersetCard k, basisTotal f E H I l
    let right := ∑ I ∈ H.powersetCard (k-row.j),
      pathMass s row.bits (winning f H (list I) (matchesAt I) row.bits)
    best H k t d r delta E.card q row * mask ((r:ℝ)/d) k E.card ≤
      max left (2*right) * q^delta := by
  intro l s left right
  unfold right
  rw [Finset.mul_sum]
  apply branch_sum H (fun I => basisTotal f E H I l)
    (fun I => 2 * pathMass s row.bits (winning f H (list I) (matchesAt I) row.bits))
    hr hd hj hq
  · intro I sub card
    exact basis_total f sub sites small (proj I) (unique I sub card.ge) dim
      (by unfold mask ratioGain; positivity)
  · intro I sub card
    have le : 2*E.card ≤ Fintype.card F := by rw [fieldSize]; omega
    exact short_total f sites le (proj H) (target I) (list I) (matchesAt I)
      row.bits delta fieldSize dim (unique H (Subset.refl _) size)
      (listed I sub card) (cap I sub card) (correct I sub card)
      (by unfold mask ratioGain; positivity)
end
end RadiusShorten
#print axioms RadiusShorten.branches
