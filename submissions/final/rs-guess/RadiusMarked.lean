import RadiusRetain

namespace RadiusShorten
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F A ι V : Type} [Field F] [AddCommGroup A] [Module F A]
  [AddCommGroup V] [Module F V] {k : ℕ}

structure Marked (old : ι → A →ₗ[F] degreeLT F k)
    (liftOld : Dual F V → A) (a : Fin k → V) (b : ι → Fin k → V)
    (x : ι → F) (E H : Finset ι) (D : List ι) : Prop where
  inside : H ⊆ E
  distinct : Set.InjOn x (E ∪ D.toFinset : Finset ι)
  nd : D.Nodup
  fresh : ∀ i ∈ D, i ∉ E
  live : ∀ φ, liftSlot liftOld a φ ∈ solutions (slot old x).eqn H
  hits : ∀ i ∈ D, a ≠ b i ∧ vectorEval a (x i) = vectorEval (b i) (x i) ∧
    ∀ φ, old i (liftOld φ) = scalar φ (b i)

def chargeFactor (k L d : ℕ) (ρ factor floor : ℝ) :=
  (1/ρ^(k-min k (L+d))) * (factor^(d + min k L - min k (L+d)) * floor)

variable {old : ι → A →ₗ[F] degreeLT F k}
    {liftOld : Dual F V → A} {a : Fin k → V} {b : ι → Fin k → V}
    {x : ι → F} {E H : Finset ι} {D : List ι}
    {ρ factor floor : ℝ} {next : Space F A k → (ι → F) → ℝ}

theorem Marked.step (h : Marked old liftOld a b x E H D)
    (one : 1 ≤ ρ) (pos : 0 ≤ factor) (nonneg : 0 ≤ floor)
    (ok : ∀ T : Space F A k, (∀ φ, liftSlot liftOld a φ ∈ T) → floor ≤ next T x)
    {J : Finset ι} (sub : J ⊆ E) (count : min k J.card = min k H.card)
    (keep : ∀ φ, liftSlot liftOld a φ ∈ solutions (slot old x).eqn J)
    {delta : ℕ} (le : delta ≤ (slot old x).extra (initialSites k J D)) :
    ρ^delta * chargeFactor k H.card D.length ρ factor floor ≤
      run old ρ factor (initialSites k J D) (testSites k J D) next x := by
  have within : initialSites k J D ⊆ E ∪ D.toFinset := by
    apply union_subset_union sub
    exact fun i hi => List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hi))
  have distinct := h.distinct.mono (show (initialSites k J D : Set ι) ⊆ _ from within)
  have live (φ : Dual F V) :
      liftSlot liftOld a φ ∈ solutions (slot old x).eqn (initialSites k J D) := by
    rw [mem_solutions]
    intro i hi
    rcases mem_union.mp hi with hj|hd
    · exact (mem_solutions _ J _).mp (keep φ) i hj
    obtain ⟨_,hit,rep⟩ := h.hits i (List.mem_of_mem_take (List.mem_toFinset.mp hd))
    exact lift_eq liftOld (old i) rep hit φ
  have lower := run_lower old liftOld a b x (testSites k J D) _ distinct live
    (fun i hi => h.hits i (List.mem_of_mem_drop hi)) one pos nonneg next ok le
  obtain ⟨c,s⟩ := charges J D h.nd (fun i hi hj => h.fresh i hi (sub hj)) count
  rw [c,show (testSites k J D).length = D.length + min k H.card -
      min k (H.card+D.length) by omega] at lower
  unfold chargeFactor
  rw [← mul_assoc,← mul_div_assoc,mul_one]
  exact lower

theorem Marked.ordinary (h : Marked old liftOld a b x E H D)
    (one : 1 ≤ ρ) (pos : 0 ≤ factor) (nonneg : 0 ≤ floor)
    (ok : ∀ T : Space F A k, (∀ φ, liftSlot liftOld a φ ∈ T) → floor ≤ next T x)
    {J : Finset ι} (sub : J ⊆ H) (count : min k J.card = min k H.card) :
    chargeFactor k H.card D.length ρ factor floor ≤
      run old ρ factor (initialSites k J D) (testSites k J D) next x := by
  simpa only [pow_zero,one_mul] using h.step one pos nonneg ok
    (Subset.trans sub h.inside) count (fun φ => solutions_anti _ sub (h.live φ))
    (Nat.zero_le _)

theorem Marked.full (h : Marked old liftOld a b x E H D)
    (one : 1 ≤ ρ) (pos : 0 ≤ factor) (nonneg : 0 ≤ floor)
    (ok : ∀ T : Space F A k, (∀ φ, liftSlot liftOld a φ ∈ T) → floor ≤ next T x)
    (size : k ≤ H.card) :
    keeps (slot old x) H E
      (fun J => run old ρ factor (initialSites k J D) (testSites k J D) next x)
      (ρ^(slot old x).extra H * chargeFactor k H.card D.length ρ factor floor) := by
  intro J sub big same
  have eq : initialSites k J D = J := by
    simp [initialSites,Nat.sub_eq_zero_of_le big]
  apply h.step one pos nonneg ok sub (by omega)
  · rw [same]
    exact h.live
  · rw [eq]
    unfold Evaluation.extra
    rw [same]

variable [Fintype F] [Fintype A]
local instance : Fintype (degreeLT F k) :=
  Fintype.ofEquiv (Fin k → F) (degreeLTEquiv F k).symm.toEquiv

theorem Marked.high (h : Marked old liftOld a b x E H D)
    (rows : List Aux) (slots) (t d r Wd : ℕ)
    (one : 1 ≤ (2:ℝ)^64/Wd) (pos : 0 ≤ factor) (nonneg : 0 ≤ floor)
    (valid : ∀ T, 0 ≤ next T x)
    (ok : ∀ T : Space F A k, (∀ φ, liftSlot liftOld a φ ∈ T) → floor ≤ next T x)
    (size : k ≤ H.card) :
    (slot old x).mass H E rows t d r Wd *
      chargeFactor k H.card D.length (2^64/Wd) factor floor ≤
    stage old (2^64/Wd) factor (law old E rows slots t d r) D next x := by
  apply sampler_lower (slot old x) h.inside rows slots t d r Wd
    (pay := fun J => run old (2^64/Wd) factor (initialSites k J D) (testSites k J D) next x)
  · intro J
    exact run_pos old (le_trans zero_le_one one) pos valid _ _
  · intro I sub card
    exact h.ordinary one pos nonneg ok sub (by omega)
  · exact h.full one pos nonneg ok size

theorem Marked.low (h : Marked old liftOld a b x E H D)
    (rows : List Aux) (slots) (t d r : ℕ) (one : 1 ≤ ρ)
    (pos : 0 ≤ factor) (nonneg : 0 ≤ floor) (valid : ∀ T, 0 ≤ next T x)
    (ok : ∀ T : Space F A k, (∀ φ, liftSlot liftOld a φ ∈ T) → floor ≤ next T x) :
    mask ((r:ℝ)/d) H.card E.card * chargeFactor k H.card D.length ρ factor floor / 64 ≤
      stage old ρ factor (law old E rows slots t d r) D next x := by
  apply le_trans _ (sampler_low (slot old x) h.inside rows slots t d r
    (pay := fun J => run old ρ factor (initialSites k J D) (testSites k J D) next x)
    (fun _ => run_pos old (le_trans zero_le_one one) pos valid _ _))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul_of_nonneg_left (h.ordinary one pos nonneg ok (Subset.refl _) rfl)
    (by unfold mask; positivity)
end
end RadiusShorten
#print axioms RadiusShorten.Marked.high
#print axioms RadiusShorten.Marked.low
