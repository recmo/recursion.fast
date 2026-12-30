import RadiusL2Experiment

namespace RadiusL2
open Finset Module RadiusShorten Polynomial
open scoped Classical
noncomputable section

variable {ι F : Type} [Field F] {t k : ℕ}

theorem top_coeff_zero (p : degreeLT F k) (I : Finset ι) (x : ι → F)
    (distinct : Set.InjOn x I) (roots : ∀ j ∈ I, p.val.eval (x j) = 0)
    (high : ∀ i : Fin (k-I.card), p.val.coeff (I.card+i.val) = 0) : p = 0 := by
  apply Subtype.ext
  change p.val = 0
  by_contra nz
  have lt := (fits_deg p).resolve_left nz
  have deg : p.val.natDegree < I.card := by
    by_contra! h
    let i : Fin (k-I.card) := ⟨p.val.natDegree-I.card,by omega⟩
    have hh := high i
    change p.val.coeff (I.card + (p.val.natDegree-I.card)) = 0 at hh
    rw [Nat.add_sub_of_le h] at hh
    exact (leadingCoeff_ne_zero.mpr nz) hh
  exact nz (determine (y:=fun _ => 0) distinct le_rfl (.inr deg) (.inl rfl) roots
    (fun _ _ => eval_zero))

def freedom (k : ℕ) (H : Fin t → Finset ι) (j : Fin t) :=
  if j.val = 0 then 0 else k-(H j).card

def pack (H : Fin t → Finset ι) (S : Submodule F (Fin t → degreeLT F k)) :
    S →ₗ[F] (∀ j : Fin t, Fin (freedom k H j) → F) where
  toFun w j i := (w.val j).val.coeff ((H j).card+i.val)
  map_add' u v := by
    funext j i
    change ((u.val j).val+(v.val j).val).coeff _ = _
    rw [coeff_add]
    rfl
  map_smul' c w := by
    funext j i
    change (c • (w.val j).val).coeff _ = _
    rw [AddMonoidAlgebra.coeff_smul_apply]
    rfl

theorem triangular (H : Fin t → Finset ι) (x : ι → F)
    (S : Submodule F (Fin t → degreeLT F k))
    (distinct : ∀ j, Set.InjOn x (H j))
    (anchor : ∀ w ∈ S, ∀ j : Fin t, j.val = 0 → w j = 0)
    (edges : ∀ w ∈ S, ∀ j, ∀ i ∈ H j,
      ∃ a < j, (w j).val.eval (x i) = (w a).val.eval (x i)) :
    finrank F S ≤ ∑ j, freedom k H j := by
  have inj : Function.Injective (pack H S) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    apply Subtype.ext
    funext j
    change w.val j = 0
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      by_cases hj : j.val = 0
      · exact anchor w.val w.property j hj
      apply top_coeff_zero _ _ _ (distinct j)
      · intro i hi
        obtain ⟨a,ha,eq⟩ := edges w.val w.property j i hi
        rw [eq,ih a ha]
        exact eval_zero
      intro i
      let v : Fin (freedom k H j) := ⟨i.val,by simp [freedom,hj]⟩
      exact congrFun (congrFun hw j) v
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at le
  simpa using le

end
end RadiusL2
#print axioms RadiusL2.triangular
