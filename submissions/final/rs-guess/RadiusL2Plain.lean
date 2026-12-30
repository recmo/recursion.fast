import RadiusL2StarRare
import RadiusPrefix

namespace RadiusL2.Plain
open Finset Module RadiusShorten Polynomial
open scoped Classical
noncomputable section

variable {F A ι : Type} [Field F] [AddCommGroup A] [Module F A] {k : ℕ}

def law (F : Type) (E : Finset ι) (d r : ℕ) : RadiusShorten.Law F ι E where
  weight _ := (ordinaryDraw E ((r:ℝ)/d) (by positivity)).wt
  pos _ := (ordinaryDraw E ((r:ℝ)/d) (by positivity)).pos
  budget _ := (ordinaryDraw E ((r:ℝ)/d) (by positivity)).budget
  past _ _ _ _ := rfl

abbrev Step (ι : Type) := RadiusShorten.Round ι

def ready (E : Finset ι) : List (Step ι) → Prop
  | [] => True
  | s::rest => s.fresh.Nodup ∧ (∀ i ∈ s.fresh, i ∉ E) ∧ ready (E ∪ s.fresh.toFinset) rest

variable [Fintype F]
local instance : Fintype (degreeLT F k) :=
  Fintype.ofEquiv (Fin k → F) (degreeLTEquiv F k).symm.toEquiv
local instance : FiniteDimensional F (degreeLT F k) :=
  Module.Finite.equiv (degreeLTEquiv F k).symm

def play (R : Rates) : List (Step ι) → ∀ {A : Type} [AddCommGroup A] [Module F A]
    [Fintype A] [FiniteDimensional F A],
    (ι → A →ₗ[F] degreeLT F R.p.k) → Finset ι → (ι → F) → ℝ
  | [], _, _, _, _, _, _, _, _ => 1
  | s::rest, _, _, _, _, _, old, E, x =>
    stage old R.rho R.factor (law F E s.d s.r)
      s.fresh (fun T => play R rest (A := ↥T) (updateOld old s T) (E ∪ s.fresh.toFinset)) x

def start (R : Rates) (ss : List (Step ι)) (x : ι → F) :=
  play R ss (A:=Fin 0 → F) (fun _ => 0) ∅ x

variable [Fintype A] [FiniteDimensional F A]

set_option maxRecDepth 4096 in
theorem play_pos (R : Rates) (ss : List (Step ι)) (old : ι → A →ₗ[F] degreeLT F R.p.k)
    (E : Finset ι) (x : ι → F) : 0 ≤ play R ss old E x := by
  induction ss generalizing A E with
  | nil => exact zero_le_one
  | cons s rest ih =>
    rw [play]
    apply stage_pos _ (zero_le_one.trans R.one) R.factor_pos.le
    intro T
    exact ih (A:=↥T) _ _

variable [Fintype ι]

theorem play_under (R : Rates) (ss : List (Step ι)) (old : ι → A →ₗ[F] degreeLT F R.p.k)
    (E : Finset ι) (ok : ready E ss) (field : Fintype.card F = 2^64)
    (p : ι → F) : Under E p (R.rho ^ finrank F A) (play R ss old E) := by
  induction ss generalizing A E p with
  | nil => exact Under.terminal fun _ => one_le_pow₀ R.one
  | cons s rest ih =>
    rw [ready] at ok
    have pos : (0:ℝ) < R.width := by exact_mod_cast R.pos
    have rate : (Fintype.card F:ℝ) = R.width*R.rho := by
      rw [field,Nat.cast_pow,Nat.cast_ofNat,Rates.rho,mul_div_cancel₀ _ pos.ne']
    have eq : R.factor = Fintype.card F / ((R.p.k:ℝ)+R.width) := by
      rw [field,Nat.cast_pow,Nat.cast_ofNat,Rates.factor]
    rw [show play R (s::rest) old E = stage old R.rho R.factor (law F E s.d s.r)
      s.fresh (fun T => play R rest (A:=↥T) (updateOld old s T) (E ∪ s.fresh.toFinset))
      by funext x; rw [play],eq]
    apply stage_under old R.one pos rate _ _ ok.1 ok.2.1
    intro T y
    exact ih (A:=↥T) _ _ ok.2.2 y

end
end RadiusL2.Plain
#print axioms RadiusL2.Plain.play_under
