import RadiusPolynomial

namespace RadiusShorten
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F A W ι : Type} [Field F] [AddCommGroup W] [Module F W]
  [AddCommGroup A] [Module F A] {k : ℕ}

theorem coeff_determine {n : ℕ} {p q : F[X]} (hp : Fits n p) (hq : Fits n q)
    (same : ∀ i : Fin n, p.coeff i = q.coeff i) : p = q := by
  ext i
  by_cases hi : i < n
  · exact same ⟨i,hi⟩
  have zero {r : F[X]} (hr : Fits n r) : r.coeff i = 0 := by
    rcases hr with h|h
    · simp [h]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [zero hp,zero hq]

variable [Fintype F]

/-- At fixed old assignment only the residual polynomial has to be recorded. -/
theorem Evaluation.residual [Fintype A] (e : Evaluation F A W ι k)
    (I : Finset ι) [Fintype (solutions e.eqn I)] (distinct : Set.InjOn e.x I) :
    finrank F (solutions e.eqn I) ≤ finrank F A + (k-I.card) := by
  let n := k-I.card
  have dec (a : A) : ∃ D : F[X] → F[X], Set.InjOn D {p | agrees e.x (e.table a) I p} ∧
      ∀ p, Fits k p → Fits n (D p) := by
    obtain ⟨_,D,inj,deg,_⟩ := remove_sites distinct I (Subset.refl _) (e.table a)
    refine ⟨D,inj,fun p hp => deg n p ?_⟩
    exact hp.imp_right (fun h => by unfold n; omega)
  let D (a : A) := Classical.choose (dec a)
  have spec (a : A) := Classical.choose_spec (dec a)
  let pack (v : solutions e.eqn I) : A × (Fin n → F) :=
    (e.proj I v,fun i => (D (e.proj I v) (e.poly v)).coeff i)
  have inj : Function.Injective pack := by
    intro u v same
    have old : e.proj I u = e.proj I v := congrArg Prod.fst same
    have matchU := e.on_sites I u
    rw [old] at matchU
    refine Subtype.ext (e.joint u v old ((spec (e.proj I v)).1 matchU (e.on_sites I v) ?_))
    apply coeff_determine ((spec _).2 _ (e.fits u)) ((spec _).2 _ (e.fits v))
    intro i
    have he : (D (e.proj I u) (e.poly u)).coeff i =
        (D (e.proj I v) (e.poly v)).coeff i := congrFun (congrArg Prod.snd same) i
    rw [old] at he
    exact he
  have le := Fintype.card_le_of_injective pack inj
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Module.card_eq_pow_finrank (K := F) (V := A),
    Module.card_eq_pow_finrank (K := F) (V := ↥(solutions e.eqn I)),← pow_add] at le
  exact le_of_not_gt (fun gt => (Nat.not_lt_of_ge le)
    (Nat.pow_lt_pow_right Fintype.one_lt_card gt))

theorem few_roots (p : F[X]) (fits : Fits k p) (nz : p ≠ 0) :
    (univ.filter (fun z : F => p.eval z = 0)).card < k := by
  let s := univ.filter (fun z : F => p.eval z = 0)
  by_contra! h
  have a : agrees id (fun _ => 0) s p := fun _ hz => (mem_filter.mp hz).2
  have b : agrees id (fun _ => 0) s (0 : F[X]) := fun _ _ => eval_zero
  exact nz (determine Function.injective_id.injOn h fits (.inl rfl) a b)

/-- The subspace left after one pair comparison at z. -/
def restrictAt (S : Submodule F W) (eqn : F → W →ₗ[F] F) (z : F) :=
  S ⊓ LinearMap.ker (eqn z)

variable [FiniteDimensional F W]

/-- Test only while some scalar solution still separates the pair. -/
theorem fresh_sum (S : Submodule F W) (eqn : F → W →ₗ[F] F)
    (w : W) (mem : w ∈ S) (p : F[X]) (fits : Fits k p) (nz : p ≠ 0)
    (eval : ∀ z, eqn z w = p.eval z)
    {ρ : ℝ} (one : 1 ≤ ρ) (fee : ℝ) (rate : (Fintype.card F : ℝ) = fee * ρ) :
    (∑ z, ρ ^ finrank F (restrictAt S eqn z)) ≤
      ((k:ℝ)+fee) * ρ ^ finrank F S := by
  have pos : 0 < ρ := lt_of_lt_of_le zero_lt_one one
  let root := fun z => p.eval z = 0
  have count : ((univ.filter root).card : ℝ) ≤ k := by
    exact_mod_cast (few_roots p fits nz).le
  have point (z : F) :
      ρ ^ finrank F (restrictAt S eqn z) ≤
        ((if root z then 1 else 0) + 1/ρ) * ρ ^ finrank F S := by
    have le : restrictAt S eqn z ≤ S := inf_le_left
    by_cases h : root z
    · rw [ite_eq_left h]
      apply le_trans _ (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_right (by positivity : 0 ≤ 1/ρ)))
      exact pow_le_pow_right₀ one (Submodule.finrank_mono le)
    · rw [ite_eq_right h,zero_add,one_div,← div_eq_inv_mul,le_div_iff₀ pos,← pow_succ]
      have lt : restrictAt S eqn z < S := by
        refine lt_of_le_not_ge le (fun ge => h ?_)
        unfold root
        rw [← eval]
        exact (Submodule.mem_inf.mp (ge mem)).2
      exact pow_le_pow_right₀ one (Submodule.finrank_lt_finrank_of_lt lt)
  apply le_trans (sum_le_sum (fun z _ => point z))
  rw [← sum_mul,sum_add_distrib,sum_boole,sum_const,card_univ,nsmul_eq_mul,rate,
    mul_assoc,mul_one_div,div_self pos.ne',mul_one]
  exact mul_le_mul_of_nonneg_right (add_le_add count (le_refl fee)) (by positivity)

end
end RadiusShorten
#print axioms RadiusShorten.fresh_sum
