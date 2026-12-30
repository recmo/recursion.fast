import RadiusSlot

namespace RadiusShorten
open Finset Module Polynomial
open scoped Classical
noncomputable section

/-- Order and first-hit labels come from a fixed first-pair pattern. -/
structure Round (ι : Type) where
  fresh : List ι
  firstHere : ι → Prop
  d : ℕ
  r : ℕ
  beta : ℕ
  loss : ℕ

variable {F A ι : Type} [Field F] [AddCommGroup A] [Module F A] {k : ℕ}

def updateOld (old : ι → A →ₗ[F] degreeLT F k) (s : Round ι)
    (T : Space F A k) (i : ι) : T →ₗ[F] degreeLT F k :=
  if s.firstHere i then (LinearMap.snd _ A _).comp T.subtype
  else (old i).comp ((LinearMap.fst _ _ _).comp T.subtype)

structure Rates where
  p : Params
  slots : 1+2*p.rows.length ≤ 64
  width : ℕ
  tilt : ℕ
  excess : ℕ
  pos : 0 < width
  le : width ≤ 2^64

def Rates.rho (R : Rates) : ℝ := (2:ℝ)^64/R.width
def Rates.factor (R : Rates) : ℝ := (2:ℝ)^64/((R.p.k:ℝ)+R.width)

def Ready (R : Rates) (E : Finset ι) : List (Round ι) → Prop
  | [] => True
  | s::rest => s.fresh.Nodup ∧ (∀ i ∈ s.fresh, i ∉ E) ∧
    SlotUpper R.p R.slots R.tilt s.d s.r R.width ∧
    Ready R (E ∪ s.fresh.toFinset) rest

variable [Fintype F]

local instance : Fintype (degreeLT F k) :=
  Fintype.ofEquiv (Fin k → F) (degreeLTEquiv F k).symm.toEquiv
local instance : FiniteDimensional F (degreeLT F k) :=
  Module.Finite.equiv (degreeLTEquiv F k).symm

def rounds (R : Rates) : List (Round ι) → ∀ {A : Type} [AddCommGroup A] [Module F A]
    [Fintype A] [FiniteDimensional F A],
    (ι → A →ₗ[F] degreeLT F R.p.k) → Finset ι → (ι → F) → ℝ
  | [], _, _, _, _, _, _, _, _ => 1
  | s::rest, _, _, _, _, _, old, E, x =>
    stage old R.rho R.factor (law old E R.p.rows R.slots R.tilt s.d s.r)
      s.fresh (fun T => rounds R rest (A := ↥T) (updateOld old s T) (E ∪ s.fresh.toFinset)) x

theorem Rates.one (R : Rates) : 1 ≤ R.rho := by
  have hw := R.pos
  unfold rho
  rw [le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast R.le

variable [Fintype A] [FiniteDimensional F A]

theorem rounds_pos (R : Rates) (ss : List (Round ι)) (old : ι → A →ₗ[F] degreeLT F R.p.k)
    (E : Finset ι) (x : ι → F) : 0 ≤ rounds R ss old E x := by
  induction ss generalizing A E with
  | nil => exact zero_le_one
  | cons s rest ih =>
    rw [rounds]
    apply stage_pos _ (le_trans zero_le_one R.one) (by unfold Rates.factor; positivity)
    intro T
    exact ih (A := ↥T) _ _

variable [Fintype ι]

theorem rounds_under (R : Rates) (ss : List (Round ι)) (old : ι → A →ₗ[F] degreeLT F R.p.k)
    (E : Finset ι) (ready : Ready R E ss) (field : Fintype.card F = 2^64)
    (p : ι → F) : Under E p (R.rho ^ finrank F A) (rounds R ss old E) := by
  induction ss generalizing A E p with
  | nil =>
    apply Under.terminal
    intro x
    exact one_le_pow₀ R.one
  | cons s rest ih =>
    rw [Ready] at ready
    obtain ⟨nd,new,cert,tail⟩ := ready
    apply cert old E s.fresh
      (fun T => rounds R rest (A := ↥T) (updateOld old s T) (E ∪ s.fresh.toFinset))
      field nd new _ p
    intro T y
    exact ih (A := ↥T) _ _ tail y

def start (R : Rates) (ss : List (Round ι)) (x : ι → F) :=
  rounds R ss (A := Fin 0 → F) (fun _ => 0) ∅ x

theorem experiment {t : ℕ} (R : Rates)
    (schedule : (ι → FirstPair t) → List (Round ι))
    (ready : ∀ pat, Ready R ∅ (schedule pat))
    (field : Fintype.card F = 2^64) {q : Fin t → ℝ} (he : 0 ≤ emptyMass q)
    (hq : ∀ i, 0 ≤ q i) (bad : Finset (ι → F))
    (large : ∀ x ∈ bad, ∃ pat, (2:ℝ)^280 ≤ patternWeight q pat * start R (schedule pat) x) :
    (bad.card : ℝ) * 2^280 ≤ Fintype.card (ι → F) := by
  apply trial_exception he hq 0 (fun pat => start R (schedule pat))
    (fun _ _ => rounds_pos _ _ _ _ _) _ bad large
  intro pat
  have h := rounds_under R (schedule pat) (A := Fin 0 → F) (fun _ => 0)
    ∅ (ready pat) field 0
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin,pow_zero] at h
  exact h
end
end RadiusShorten
#print axioms RadiusShorten.experiment
