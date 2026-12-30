import RadiusL2Paid

namespace RadiusL2.Plain
open RadiusShorten Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F V A ι : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup A] [Module F A] {k : ℕ}

inductive Path (R : Rates) (x : ι → F) :
    (ι → Fin R.p.k → V) → Finset ι → List (Step ι) → ℝ → Prop where
  | done (b E) : Path R x b E [] 1
  | step {s : Step ι} {b E H rest tail here} (a : Fin R.p.k → V)
    (credit : Credit R.p.k 590 s.beta) (size : H.card ≤ 590)
    (sub : H ⊆ E) (distinct : Set.InjOn x (E ∪ s.fresh.toFinset : Finset ι))
    (nd : s.fresh.Nodup) (new : ∀ i ∈ s.fresh, i ∉ E)
    (past : ∀ i ∈ H, vectorEval a (x i) = vectorEval (b i) (x i))
    (fresh : ∀ i ∈ s.fresh, a ≠ b i ∧ vectorEval a (x i) = vectorEval (b i) (x i))
    (pos : 0 ≤ here) (score : affordable R s E H tail here)
    (future : Path R x (updateFirst b s a) (E ∪ s.fresh.toFinset) rest tail) :
    Path R x b E (s::rest) here

variable {R : Rates} {x : ι → F} {b : ι → Fin R.p.k → V} {E : Finset ι}
    {ss : List (Step ι)} {amount : ℝ}

theorem Path.nonneg (path : Path R x b E ss amount) : 0 ≤ amount := by
  cases path with
  | done => exact zero_le_one
  | step _ _ _ _ _ _ _ _ _ pos => exact pos

variable [Fintype F] [Fintype A] [FiniteDimensional F A]

local instance : Fintype (degreeLT F k) :=
  Fintype.ofEquiv (Fin k → F) (degreeLTEquiv F k).symm.toEquiv
local instance : FiniteDimensional F (degreeLT F k) :=
  Module.Finite.equiv (degreeLTEquiv F k).symm

theorem Path.lower (path : Path R x b E ss amount)
    (old : ι → A →ₗ[F] degreeLT F R.p.k)
    (project : Projects old b) : 128^ss.length * amount ≤ play R ss old E x := by
  induction path generalizing A with
  | done b E => simp [play]
  | @step s b E H rest tail here a credit size sub distinct nd new past fresh pos score future ih =>
    obtain ⟨lift,rep⟩ := project
    have marked : Marked old lift a b x E H s.fresh := by
      refine ⟨sub, distinct, nd, new, ?_, ?_⟩
      · intro φ
        rw [mem_solutions]
        exact fun i hi => lift_eq lift (old i) (rep i) (past i hi) φ
      · exact fun i hi => ⟨(fresh i hi).1,(fresh i hi).2,rep i⟩
    let cont (T : Space F A R.p.k) := play R rest (A := ↥T) (updateOld old s T) (E ∪ s.fresh.toFinset)
    have valid (T) : 0 ≤ cont T x := play_pos R rest (A := ↥T) _ _ _
    have ok (T : Space F A R.p.k) (live : ∀ φ, liftSlot lift a φ ∈ T) : 128^rest.length * tail ≤ cont T x :=
      ih (A := ↥T) _ (project_next rep s T live)
    rw [List.length_cons,pow_succ,mul_assoc,play]
    exact step_bound marked credit size future.nonneg pos score cont valid (by positivity) ok

theorem Path.initial (path : Path R x (0 : ι → Fin R.p.k → V) ∅ ss amount) :
    128^ss.length*amount ≤ start R ss x := by
  apply path.lower (A := Fin 0 → F) (fun _ => 0)
  refine ⟨fun _ => 0,?_⟩
  intro i φ
  apply (degreeLTEquiv F _).injective
  simp [scalar]
  rfl

end
end RadiusL2.Plain
#print axioms RadiusL2.Plain.Path.initial
