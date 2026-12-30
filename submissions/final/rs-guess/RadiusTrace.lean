import RadiusRounds

namespace RadiusShorten
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F V A ι : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup A] [Module F A] {k : ℕ}

def updateFirst (b : ι → Fin k → V) (s : Round ι) (a : Fin k → V) (i : ι) :=
  if s.firstHere i then a else b i

def Projects (old : ι → A →ₗ[F] degreeLT F k) (b : ι → Fin k → V) :=
  ∃ lift : Dual F V → A, ∀ i φ, old i (lift φ) = scalar φ (b i)

theorem project_next {old : ι → A →ₗ[F] degreeLT F k} {b : ι → Fin k → V}
    {lift : Dual F V → A} (rep : ∀ i φ, old i (lift φ) = scalar φ (b i))
    {a : Fin k → V} (s : Round ι) (T : Space F A k)
    (live : ∀ φ, liftSlot lift a φ ∈ T) :
    Projects (A := ↥T) (updateOld old s T) (updateFirst b s a) := by
  refine ⟨fun φ => ⟨_,live φ⟩,?_⟩
  intro i φ
  unfold updateOld updateFirst
  split
  · rfl
  · exact rep i φ

/-- Only witness data enter the score relation. There is no random assignment here. -/
def affordable (R : Rates) (s : Round ι) (E H : Finset ι) (tail here : ℝ) :=
  let B := min R.p.k H.card
  let c := chargeFactor R.p.k H.card s.fresh.length R.rho R.factor tail
  (128*here)^U * 2^(if R.p.k ≤ H.card then s.loss*U else 0) ≤
    (2:ℝ)^(s.beta*(H.card-B)) * (mask ((s.r:ℝ)/s.d) B E.card * c)^U

inductive Trace (R : Rates) (x : ι → F) :
    (ι → Fin R.p.k → V) → Finset ι → List (Round ι) → ℝ → Prop where
  | done (b E) : Trace R x b E [] 1
  | step {s : Round ι} {b E H rest tail here} (a : Fin R.p.k → V)
    (lower : SlotLower R.p R.slots R.excess R.tilt s.d s.r R.width s.beta s.loss)
    (size : H.card ≤ R.p.k+R.excess) (small : E.card ≤ 12582912)
    (aux : ∀ row ∈ R.p.rows, AuxBound x E row.j row.gap row.bits)
    (sub : H ⊆ E) (distinct : Set.InjOn x (E ∪ s.fresh.toFinset : Finset ι))
    (nd : s.fresh.Nodup) (new : ∀ i ∈ s.fresh, i ∉ E)
    (past : ∀ i ∈ H, vectorEval a (x i) = vectorEval (b i) (x i))
    (fresh : ∀ i ∈ s.fresh, a ≠ b i ∧ vectorEval a (x i) = vectorEval (b i) (x i))
    (pos : 0 ≤ here) (score : affordable R s E H tail here)
    (future : Trace R x (updateFirst b s a) (E ∪ s.fresh.toFinset) rest tail) :
    Trace R x b E (s::rest) here

variable {R : Rates} {x : ι → F} {b : ι → Fin R.p.k → V} {E : Finset ι}
    {ss : List (Round ι)} {amount : ℝ}

theorem Trace.nonneg (path : Trace R x b E ss amount) : 0 ≤ amount := by
  cases path with
  | done => exact zero_le_one
  | step _ _ _ _ _ _ _ _ _ _ _ pos => exact pos

variable [Fintype F] [Fintype A] [FiniteDimensional F A]

local instance : Fintype (degreeLT F k) :=
  Fintype.ofEquiv (Fin k → F) (degreeLTEquiv F k).symm.toEquiv
local instance : FiniteDimensional F (degreeLT F k) :=
  Module.Finite.equiv (degreeLTEquiv F k).symm

theorem Trace.lower (path : Trace R x b E ss amount)
    (field : Fintype.card F = 2^64) (old : ι → A →ₗ[F] degreeLT F R.p.k)
    (project : Projects old b) : amount ≤ rounds R ss old E x := by
  induction path generalizing A with
  | done b E => rw [rounds]
  | @step s b E H rest tail here a lower size small aux sub distinct nd new past fresh pos score future ih =>
    obtain ⟨lift,rep⟩ := project
    have marked : Marked old lift a b x E H s.fresh := by
      refine ⟨sub, distinct, nd, new, ?_, ?_⟩
      · intro φ
        rw [mem_solutions]
        exact fun i hi => lift_eq lift (old i) (rep i) (past i hi) φ
      · exact fun i hi => ⟨(fresh i hi).1,(fresh i hi).2,rep i⟩
    let cont (T : Space F A R.p.k) := rounds R rest (A := ↥T) (updateOld old s T) (E ∪ s.fresh.toFinset)
    have valid (T) : 0 ≤ cont T x := rounds_pos R rest (A := ↥T) _ _ _
    have ok (T : Space F A R.p.k) (live : ∀ φ, liftSlot lift a φ ∈ T) : tail ≤ cont T x :=
      ih (A := ↥T) _ (project_next rep s T live)
    have bound := lower (next := cont) marked size small field aux future.nonneg valid ok
    have paid : (128*here)^U ≤ (128 * rounds R (s::rest) old E x)^U := by
      rw [rounds]
      unfold affordable at score
      exact le_of_mul_le_mul_right (le_trans score bound) (by positivity)
    have hn := rounds_pos R (s::rest) old E x
    exact le_of_mul_le_mul_left ((pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by decide : U ≠ 0)).mp paid) (by norm_num)

theorem Trace.initial (path : Trace R x (0 : ι → Fin R.p.k → V) ∅ ss amount)
    (field : Fintype.card F = 2^64) : amount ≤ start R ss x := by
  apply path.lower (A := Fin 0 → F) field (fun _ => 0)
  refine ⟨fun _ => 0,?_⟩
  intro i φ
  apply (degreeLTEquiv F _).injective
  simp [scalar]
  rfl

/-- Every bad assignment needs just one deterministic marked trace. -/
theorem counted [Fintype ι] {t : ℕ} (R : Rates)
    (schedule : (ι → FirstPair t) → List (Round ι))
    (ready : ∀ pat, Ready R ∅ (schedule pat))
    (field : Fintype.card F = 2^64) {q : Fin t → ℝ} (he : 0 ≤ emptyMass q)
    (hq : ∀ i, 0 ≤ q i) (bad : Finset (ι → F))
    (witness : ∀ x ∈ bad, ∃ pat amount,
      Trace R x (0 : ι → Fin R.p.k → V) ∅ (schedule pat) amount ∧
      (2:ℝ)^280 ≤ patternWeight q pat * amount) :
    (bad.card : ℝ) * 2^280 ≤ Fintype.card (ι → F) := by
  apply experiment R schedule ready field he hq bad
  intro x hx
  obtain ⟨pat,amount,path,paid⟩ := witness x hx
  exact ⟨pat,paid.trans (mul_le_mul_of_nonneg_left (path.initial field) (pattern_pos he hq pat))⟩

end
end RadiusShorten
#print axioms RadiusShorten.counted
