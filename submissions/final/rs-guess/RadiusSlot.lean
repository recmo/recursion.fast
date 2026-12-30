import RadiusMarked

namespace RadiusShorten
open Finset Module Polynomial
open scoped Classical
noncomputable section

theorem product_bound {B D u : ℕ} {m c s y : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c)
    (price : (2:ℝ)^B * y^u ≤ (128*m)^u * 2^D)
    (earned : m*c ≤ s) :
    (2:ℝ)^B * (y*c)^u ≤ (128*s)^u * 2^D := by
  rw [mul_pow,← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right price (pow_nonneg hc u))
  rw [mul_right_comm,← mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left earned (by norm_num : (0:ℝ) ≤ 128)) _) (by positivity)

theorem mixture_nonneg {rows : List Aux} {o : ℝ} {l r : Aux → ℝ}
    (ho : 0 ≤ o) (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ r i) : 0 ≤ mixture o l r rows :=
  div_nonneg (add_nonneg ho
    (sum_bounds _ (fun i => add_nonneg (hl i) (hr i)) rows).1) (by norm_num)

variable {F A ι V : Type} [Field F] [AddCommGroup A] [Module F A]
  [AddCommGroup V] [Module F V] {k : ℕ}
  {old : ι → A →ₗ[F] degreeLT F k}
  {liftOld : Dual F V → A} {a : Fin k → V} {b : ι → Fin k → V}
  {x : ι → F} {E H : Finset ι} {D : List ι}
  {factor floor : ℝ} {next : Space F A k → (ι → F) → ℝ}
  [Fintype F] [Fintype A]

local instance : Fintype (degreeLT F k) :=
  Fintype.ofEquiv (Fin k → F) (degreeLTEquiv F k).symm.toEquiv

theorem slot_mass_pos (e : Evaluation F A (A × degreeLT F k) ι k)
    (H E : Finset ι) (rows : List Aux) (t d r Wd : ℕ) :
    0 ≤ e.mass H E rows t d r Wd := by
  apply mixture_nonneg
  · unfold mask; positivity
  · intro row
    apply mul_nonneg _ (by positivity)
    unfold Evaluation.leftMass
    dsimp only
    apply sum_nonneg
    intro I _
    apply sum_nonneg
    intro J _
    unfold extensionMass mask ratioGain
    have : (0:ℝ) ≤ 1-1/2^15 := by norm_num
    positivity
  · intro row
    apply mul_nonneg _ (by positivity)
    unfold Evaluation.rightMass
    dsimp only
    apply sum_nonneg
    intro I _
    unfold pathMass mask ratioGain
    positivity

theorem Marked.bound (h : Marked old liftOld a b x E H D)
    (rows : List Aux) (slots) (t d r Wd beta loss : ℕ)
    (one : 1 ≤ (2:ℝ)^64/Wd) (pos : 0 ≤ factor) (nonneg : 0 ≤ floor)
    (valid : ∀ T, 0 ≤ next T x)
    (ok : ∀ T : Space F A k, (∀ φ, liftSlot liftOld a φ ∈ T) → floor ≤ next T x)
    (price : k ≤ H.card →
      (2:ℝ)^(beta*(H.card-k)) * mask ((r:ℝ)/d) k E.card ^ U ≤
      (128*(slot old x).mass H E rows t d r Wd)^U * 2^(loss*U)) :
    let B := min k H.card
    let c := chargeFactor k H.card D.length (2^64/Wd) factor floor
    let s := stage old (2^64/Wd) factor (law old E rows slots t d r) D next x
    (2:ℝ)^(beta*(H.card-B)) * (mask ((r:ℝ)/d) B E.card * c)^U ≤
      (128*s)^U * 2^(if k ≤ H.card then loss*U else 0) := by
  intro B c s
  have hc : 0 ≤ c := by unfold c chargeFactor; positivity
  unfold B
  by_cases size : k ≤ H.card
  · rw [min_eq_left size,ite_eq_left size]
    exact product_bound (slot_mass_pos _ _ _ _ _ _ _ _) hc (price size)
      (h.high rows slots t d r Wd one pos nonneg valid ok size)
  · rw [min_eq_right (le_of_not_ge size),Nat.sub_self,Nat.mul_zero,pow_zero,one_mul,
      ite_eq_right size,pow_zero,mul_one]
    have hs : 0 ≤ s := stage_pos _ (le_trans zero_le_one one) pos _ _ _ _ valid
    apply pow_le_pow_left₀ (mul_nonneg (by unfold mask; positivity) hc)
    have low := h.low rows slots t d r one pos nonneg valid ok
    apply le_trans ((div_le_iff₀ (by norm_num : (0:ℝ) < 64)).mp low)
    rw [mul_comm _ (64:ℝ)]
    exact mul_le_mul_of_nonneg_right (by norm_num : (64:ℝ) ≤ 128) hs

theorem width_le {u Wd z : ℕ} (u_pos : u ≠ 0)
    (price : RadiusLog.Bound u (2^64) Wd z) : Wd ≤ 2^64 := by
  apply le_of_not_gt
  intro bad
  exact (not_lt_of_ge (le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos z)) price))
    (Nat.pow_lt_pow_left bad u_pos)

/-- Every feasible continuation with the indicated lower bound earns the slot score. -/
def SlotLower (p : Params) (slots : 1+2*p.rows.length ≤ 64)
    (excess t d r Wd beta loss : ℕ) : Prop :=
  ∀ {F A ι V : Type} [Field F] [AddCommGroup A] [Module F A] [AddCommGroup V] [Module F V]
    [Fintype F] [Fintype A] [FiniteDimensional F A]
    {old : ι → A →ₗ[F] degreeLT F p.k} {liftOld : Dual F V → A} {a : Fin p.k → V}
    {b : ι → Fin p.k → V} {x : ι → F} {E H : Finset ι} {D : List ι}
    {floor : ℝ} {next : Space F A p.k → (ι → F) → ℝ},
    Marked old liftOld a b x E H D → H.card ≤ p.k+excess → E.card ≤ 12582912 →
    Fintype.card F = 2^64 →
    (∀ row ∈ p.rows, AuxBound x E row.j row.gap row.bits) →
    0 ≤ floor → (∀ T, 0 ≤ next T x) →
    (∀ T : Space F A p.k, (∀ φ, liftSlot liftOld a φ ∈ T) → floor ≤ next T x) →
    let B := min p.k H.card
    let f := (2:ℝ)^64/((p.k:ℝ)+Wd)
    let c := chargeFactor p.k H.card D.length (2^64/Wd) f floor
    let s := stage old (2^64/Wd) f (law old E p.rows slots t d r) D next x
    (2:ℝ)^(beta*(H.card-B)) * (mask ((r:ℝ)/d) B E.card * c)^U ≤
      (128*s)^U * 2^(if p.k ≤ H.card then loss*U else 0)

local instance : FiniteDimensional F (degreeLT F k) :=
  Module.Finite.equiv (degreeLTEquiv F k).symm

theorem certified_lower {p : Params} {excess t d r Wd beta loss : ℕ}
    (slots : 1+2*p.rows.length ≤ 64) (ht : t ≤ U) (hr : 0 < r)
    (hd : 0 < d) (hw : 0 < Wd) (rank : RadiusLog.Bound U (2^64) Wd (15*U+49*t))
    (price : ∀ i ≤ excess, ExactCredit p t loss beta d r i) :
    SlotLower p slots excess t d r Wd beta loss := by
  intro F A ι V _ _ _ _ _ _ _ _ old liftOld a b x E H D floor next h size small fieldSize aux nn valid ok
  have one : 1 ≤ (2:ℝ)^64/Wd := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast width_le (by decide : U ≠ 0) rank
  apply h.bound p.rows slots t d r Wd beta loss one (by positivity) nn valid ok
  intro big
  have inj := h.distinct.mono (show (E : Set ι) ⊆ ↑(E ∪ D.toFinset : Finset ι) from
    fun _ hi => mem_union_left _ hi)
  apply (slot old x).mixture_bound
  exact (slot old x).rule h.inside small inj fieldSize rfl
    (show H.card = p.k+(H.card-p.k) by omega) ht hr hd hw rank
    (price _ (by omega)) aux

def SlotUpper (p : Params) (slots : 1+2*p.rows.length ≤ 64) (t d r Wd : ℕ) : Prop :=
  ∀ {F A ι : Type} [Field F] [AddCommGroup A] [Module F A]
    [Fintype F] [Fintype ι] [Fintype A] [FiniteDimensional F A]
    (old : ι → A →ₗ[F] degreeLT F p.k) (E : Finset ι) (D : List ι)
    (next : Space F A p.k → (ι → F) → ℝ),
    Fintype.card F = 2^64 → D.Nodup → (∀ i ∈ D, i ∉ E) →
    (∀ (T : Space F A p.k) y, Under (E ∪ D.toFinset) y
      (((2:ℝ)^64/Wd)^finrank F T) (next T)) →
    ∀ y, Under E y (((2:ℝ)^64/Wd)^finrank F A)
      (stage old (2^64/Wd) (2^64/((p.k:ℝ)+Wd)) (law old E p.rows slots t d r) D next)

theorem certified_upper {p : Params} {t d r Wd : ℕ}
    (slots : 1+2*p.rows.length ≤ 64) (hw : 0 < Wd)
    (rank : RadiusLog.Bound U (2^64) Wd (15*U+49*t)) :
    SlotUpper p slots t d r Wd := by
  intro F A ι _ _ _ _ _ _ _ old E D next fieldSize nd fresh ok y
  have one : 1 ≤ (2:ℝ)^64/Wd := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast width_le (by decide : U ≠ 0) rank
  have field : (Fintype.card F : ℝ) = 2^64 := by exact_mod_cast fieldSize
  have rate : (Fintype.card F : ℝ) = Wd * ((2:ℝ)^64 / Wd) := by
    rw [field,mul_div_cancel₀ _ (by positivity)]
  have result := stage_under old one (by positivity) rate
    (law old E p.rows slots t d r) D nd fresh next ok y
  rw [field] at result
  exact result

end
end RadiusShorten
#print axioms RadiusShorten.certified_upper
#print axioms RadiusShorten.certified_lower
