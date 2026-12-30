import RadiusMasks
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RadiusShorten
open Finset
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]

def accidental (f : V →ₗ[F] F) : Finset V :=
  univ.filter (fun v => f ≠ 0 ∧ f v = 0)

/-- Each accidental equality loses a factor of the field size. -/
theorem accidental_card (f : V →ₗ[F] F) :
    (accidental f).card * Fintype.card F ≤ Fintype.card V := by
  by_cases z : f = 0
  · simp [accidental,z]
  obtain ⟨w,hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra! h
    exact z (LinearMap.ext h)
  let send (p : ↥(accidental f) × F) := p.1.val + p.2 • w
  have inj : Function.Injective send := by
    rintro ⟨⟨a,ha⟩,s⟩ ⟨⟨b,hb⟩,t⟩ eq
    change a + s • w = b + t • w at eq
    have e := congrArg f eq
    simp only [map_add,map_smul,smul_eq_mul,(mem_filter.mp ha).2.2,
      (mem_filter.mp hb).2.2,zero_add] at e
    have st := mul_right_cancel₀ hw e
    subst t
    have ab := add_right_cancel eq
    subst b
    rfl
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective send inj

variable {ι : Type}

def clean (sites : Finset ι) (f : ι → V →ₗ[F] F) : Finset V :=
  univ \ sites.biUnion (fun i => accidental (f i))

omit [Fintype F] in
theorem clean_match {sites : Finset ι} {f : ι → V →ₗ[F] F}
    {v : V} (hv : v ∈ clean sites f) {i : ι} (hi : i ∈ sites) (eq : f i v = 0) :
    f i = 0 := by
  by_contra h
  exact (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,h,eq⟩⟩)

theorem clean_card (sites : Finset ι) (f : ι → V →ₗ[F] F)
    (small : 2*sites.card ≤ Fintype.card F) :
    Fintype.card V ≤ 2*(clean sites f).card := by
  let bad := fun i => accidental (f i)
  have size := card_biUnion_le_card_mul sites bad (Fintype.card V / Fintype.card F)
    (fun i _ => (Nat.le_div_iff_mul_le (Fintype.card_pos (α := F))).2 (accidental_card (f i)))
  have half : 2*(sites.biUnion bad).card ≤ Fintype.card V := by
    apply le_trans (Nat.mul_le_mul_left 2 size)
    rw [← Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ small) (Nat.mul_div_le _ _)
  have tot := card_sdiff_add_card_eq_card (subset_univ (sites.biUnion bad))
  rw [card_univ] at tot
  change Fintype.card V ≤ 2*(univ \ sites.biUnion bad).card
  omega

variable {P A : Type}

/-- Pad with aborts and reject an overfull list. The draw depends only on the list. -/
def draw (b : ℕ) (L : Finset P) (i : Fin (2^b)) : Option P :=
  if h : Fintype.card ↥L ≤ Fintype.card (Fin (2^b)) then
    let e := Classical.choice (Function.Embedding.nonempty_of_card_le h)
    (Function.partialInv e i).map Subtype.val
  else none

theorem draw_hits {b : ℕ} {L : Finset P} {p : P}
    (cap : L.card ≤ 2^b) (hp : p ∈ L) :
    ∃ i, draw b L i = some p := by
  have h : Fintype.card ↥L ≤ Fintype.card (Fin (2^b)) := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using cap
  let e := Classical.choice (Function.Embedding.nonempty_of_card_le h)
  let x : ↥L := ⟨p,hp⟩
  refine ⟨e x,?_⟩
  rw [draw,dite_eq_left h]
  change (Function.partialInv e (e x)).map Subtype.val = _
  rw [Function.partialInv_left e.injective]
  rfl

variable [Fintype A]

def success (S : Finset V) (project : V → A) (target : V → P)
    (candidates : A → Finset P) (b : ℕ) : Finset (A × Fin (2^b)) :=
  univ.filter fun z => ∃ v ∈ S, project v = z.1 ∧ draw b (candidates z.1) z.2 = some (target v)

omit [AddCommGroup V] [Fintype V] in
theorem success_card (S : Finset V) (project : V → A) (target : V → P)
    (candidates : A → Finset P) (b : ℕ) (inj : Function.Injective project)
    (listed : ∀ v ∈ S, target v ∈ candidates (project v))
    (cap : ∀ v ∈ S, (candidates (project v)).card ≤ 2^b) :
    S.card ≤ (success S project target candidates b).card := by
  have exists_slot (v : ↥S) := draw_hits (cap v v.property) (listed v v.property)
  let slot (v : ↥S) := Classical.choose (exists_slot v)
  let send (v : ↥S) : ↥(success S project target candidates b) :=
    ⟨(project v, slot v), mem_filter.mpr ⟨mem_univ _,v,v.property,rfl,
      Classical.choose_spec (exists_slot v)⟩⟩
  have unique : Function.Injective send := by
    intro x y he
    exact Subtype.ext (inj (congrArg (fun z => z.val.1) he))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective send unique

variable [AddCommGroup A] [Module F A]

theorem projection_count (sites : Finset ι) (f : ι → V →ₗ[F] F)
    (project : V → A) (target : V → P) (candidates : A → Finset P) (b delta : ℕ)
    (small : 2*sites.card ≤ Fintype.card F)
    (dim : Module.finrank F A = Module.finrank F V + delta)
    (inj : Function.Injective project)
    (listed : ∀ v ∈ clean sites f, target v ∈ candidates (project v))
    (cap : ∀ v ∈ clean sites f, (candidates (project v)).card ≤ 2^b) :
    Fintype.card A ≤ 2 * (success (clean sites f) project target candidates b).card *
        Fintype.card F ^ delta := by
  have num := success_card (clean sites f) project target candidates b inj listed cap
  have h := le_trans (clean_card sites f small) (Nat.mul_le_mul_left 2 num)
  rw [Module.card_eq_pow_finrank (K := F)] at h ⊢
  rw [dim,pow_add]
  exact Nat.mul_le_mul_right _ h

def pathMass (q : ℝ) (b : ℕ) (S : Finset (A × Fin (2^b))) :=
  q * S.card / (Fintype.card A * (2:ℝ)^b)

theorem short_path (sites : Finset ι) (f : ι → V →ₗ[F] F)
    (project : V → A) (target : V → P) (candidates : A → Finset P) (b delta : ℕ)
    (fieldSize : Fintype.card F = 2^64) (small : 2*sites.card ≤ Fintype.card F)
    (dim : Module.finrank F A = Module.finrank F V + delta)
    (inj : Function.Injective project)
    (listed : ∀ v ∈ clean sites f, target v ∈ candidates (project v))
    (cap : ∀ v ∈ clean sites f, (candidates (project v)).card ≤ 2^b)
    {q : ℝ} (hq : 0 ≤ q) :
    q / (2^b * ((2:ℝ)^64)^delta) ≤
      2 * pathMass q b (success (clean sites f) project target candidates b) := by
  have h := projection_count sites f project target candidates b delta small dim inj listed cap
  rw [fieldSize] at h
  let s := success (clean sites f) project target candidates b
  have cmp : (Fintype.card A : ℝ) ≤ 2 * (s.card : ℝ) * ((2:ℝ)^64)^delta := by
    exact_mod_cast h
  have pos : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  unfold pathMass
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cmp
    (by positivity : 0 ≤ (2:ℝ)^b)) hq
  exact le_trans he (le_of_eq (by unfold s; ac_rfl))

end
end RadiusShorten
#print axioms RadiusShorten.short_path
