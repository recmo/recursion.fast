import RadiusL2Dual

namespace RadiusL2
open Finset RadiusHistory RadiusHistory.Law
noncomputable section

/-- Each contribution already includes its positive multiplier, the fee,
the repeat allowance and the reserve, divided by its rank budget. -/
def blend {τ : Type} (T : Finset τ) (score : τ → ℝ → ℝ → ℝ) (y p : ℝ) :=
  ∑ t ∈ T, score t y p

structure Band where
  l : ℝ
  h : ℝ
  dual : ℝ
  fee : ℝ
  cap : ℝ
  out : ℝ
  pre : ℝ
  hd : 0 ≤ dual
  hf : 0 ≤ fee
  margin : 0 < mix (target/590) out pre

def Band.valid (B : Band) (score : ℝ → ℝ → ℝ) :=
  (∀ y, 0 < y → y ≤ B.h → B.out ≤ score y 0 + adjust B.dual B.fee B.cap y 0) ∧
  (∀ y, B.l ≤ y → 0 < y → y ≤ 1 → B.pre ≤ score y 1 + adjust B.dual B.fee B.cap y 1)

namespace Selection
variable {α ι τ : Type} [Fintype ι] {s : α → Finset ι} (P : Selection s target)

def value (score : ℝ → ℝ → ℝ) :=
  avg P.inc (fun i => mix (P.chosen.p i) (score (P.y i) 0) (score (P.y i) 1))

theorem blend_value (T : Finset τ) (score : τ → ℝ → ℝ → ℝ) :
    P.value (blend T score) = ∑ t ∈ T, P.value (score t) := by
  unfold value mix blend
  simp only [mul_sum,← sum_add_distrib]
  exact avg_sum P.inc T (fun t i =>
    (1-P.chosen.p i)*score t (P.y i) 0 + P.chosen.p i*score t (P.y i) 1)

theorem wins (n : Fintype.card ι = 2752512) (size : ∀ a, (s a).card = 590)
    {T : Finset τ} {score : τ → ℝ → ℝ → ℝ} (B : Band)
    (hw : B.fee = 0 ∨ width P.chosen.p ≤ B.cap*target)
    (hl : B.l ≤ P.θ) (hh : P.θ ≤ B.h) (good : B.valid (blend T score)) :
    ∃ t ∈ T, 0 < P.value (score t) := by
  have h : 0 < P.value (blend T score) :=
    P.reduce n size B.hd B.hf hw hl hh _ good.1 good.2 B.margin
  rw [P.blend_value] at h
  by_contra! h'
  exact h.not_ge (sum_nonpos h')

theorem region [Fintype α] (n : Fintype.card ι = 2752512)
    (many : 2^76 < Fintype.card α) (size : ∀ a, (s a).card = 590)
    {T : Finset τ} {score : τ → ℝ → ℝ → ℝ}
    (required : τ → ℝ) (active : τ → ℝ → Prop)
    (cover : ∀ (cap N z : ℝ), ((cap = 2 ∧ N = 159503725) ∨ (cap = 0 ∧ N = 2552059616)) →
      z ∈ Set.Ioc (0:ℝ) 1 →
      ∃ (B : Band) (U : Finset τ), U ⊆ T ∧
        (B.fee = 0 ∨ (B.cap = cap ∧ cap = 2)) ∧ B.l ≤ z ∧ z ≤ B.h ∧
        B.valid (blend U score) ∧ ∀ t ∈ U, required t ≤ N ∧ active t z) :
    ∃ t ∈ T, required t ≤ P.A.card ∧ active t P.θ ∧ 0 < P.value (score t) := by
  obtain ⟨_,small,cases⟩ := size_test P n many size
  have r : ∃ cap N : ℝ, ((cap = 2 ∧ N = 159503725) ∨ (cap = 0 ∧ N = 2552059616)) ∧
      (cap = 2 → width P.chosen.p ≤ cap*target) ∧ N ≤ P.A.card := by
    rcases cases with h|h
    · exact ⟨2,159503725,.inl ⟨rfl,rfl⟩,fun _ => h,by exact_mod_cast small⟩
    exact ⟨0,2552059616,.inr ⟨rfl,rfl⟩,by norm_num,by exact_mod_cast h⟩
  obtain ⟨cap,N,hc,hw,hn⟩ := r
  obtain ⟨B,U,sub,fee,l,h,good,req⟩ := cover cap N P.θ hc P.cutoff
  have bound : B.fee = 0 ∨ width P.chosen.p ≤ B.cap*target := by
    rcases fee with e|⟨e,h2⟩
    · exact .inl e
    exact .inr (e.symm ▸ hw h2)
  obtain ⟨t,ht,won⟩ := P.wins n size B bound l h good
  exact ⟨t,sub ht,(req t ht).1.trans hn,(req t ht).2,won⟩

end Selection
end
end RadiusL2
#print axioms RadiusL2.Selection.region
