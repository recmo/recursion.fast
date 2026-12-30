import RadiusDesign
import RadiusConstraints

namespace RadiusShorten
open Finset RadiusHistory
open scoped Classical
noncomputable section

variable {α ι V F : Type} [Field F] [AddCommGroup V] [Module F V]
  {s : α → Finset ι} {x : ι → F} {k : ℕ} {f : α → Fin k → V}

theorem Agrees.overlap (ok : Agrees x s f) (a b : α) (ne : b ≠ a) :
    (s a ∩ s b).card < k := by
  by_contra! h
  obtain ⟨φ,diff⟩ := distinguish (F:=F) (show f a ≠ f b from fun e => ne (ok.inj e).symm)
  have distinct : Set.InjOn x (s a ∩ s b : Finset ι) :=
    by apply ok.distinct.mono; exact fun _ hj => ⟨a,(mem_inter.mp hj).1⟩
  apply diff
  apply Subtype.ext
  apply determine (y := fun j => φ (vectorEval (f a) (x j))) distinct h
    (fits_deg (scalar φ (f a))) (fits_deg (scalar φ (f b)))
  · intro j _
    rw [scalar_eval]
  · intro j hj
    rw [scalar_eval,← ok.common a b j (mem_inter.mp hj).1 (mem_inter.mp hj).2]

theorem Agrees.restrict {β : Type} (ok : Agrees x s f) (g : β → α) (hg : Function.Injective g) :
    Agrees x (fun y => s (g y)) (fun y => f (g y)) := by
  refine ⟨ok.inj.comp hg,ok.distinct.mono ?_,fun a b => ok.common (g a) (g b)⟩
  rintro j ⟨y,e⟩
  exact ⟨g y,e⟩

namespace Grouped.Design

variable [Fintype α] [Fintype ι] (b : Design)

def income (P : Maximum α ι) (δ : ℝ) :=
  let fixed := Fintype.card ι * biasedLog b.emptyLog -
    (-biasedLog b.rank*b.R.p.k+7) * (b.t-1:ℕ)
  let total := ∑ i ∈ range b.t, Deletion.slot P i b.R.p.k (b.rate i)
  let rate := money b.c.span + (-biasedLog b.rank - scaledLog b.f) + money b.c.clip
  (fixed + total - 280 - rate*P.m*b.t.choose 2*δ) / ((b.t-1:ℕ) * (b.R.p.k:ℝ))

variable {b}

theorem income_nonpos [Fintype F] (h : b.Valid) (P : Maximum α ι)
    {g : α → Fin b.R.p.k → V}
    (field : Fintype.card F = 2^64) (safe : x ∉ (protocol h).bad ι F)
    (small : Fintype.card ι ≤ 12582912) (size : P.m ≤ b.R.p.k+b.R.excess)
    (aux : ∀ row ∈ b.R.p.rows, AuxBound x univ row.j row.gap row.bits)
    (ok : Agrees x P.s g) {δ : ℝ} (collision : (∑ u, P.w u^2) ≤ δ) :
    b.income P δ ≤ 0 := by
  let T := protocol h
  let r := T.base (Fintype.card ι) +
    (∑ i ∈ range T.t, Deletion.slot P i T.R.p.k (T.p i)) - 280 - T.c.rate*P.m*T.t.choose 2*δ
  have eq : avg P.p (fun _ => r) = r := by simp [avg,← sum_mul,P.pmass]
  have hr := T.score_mean P field safe small size aux ok collision (fun _ => r) eq.le
  rw [eq] at hr
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  exact le_trans (sub_le_sub (sub_le_sub (add_le_add (base_bound h _) le_rfl) le_rfl) le_rfl) hr

end Grouped.Design
end
end RadiusShorten
#print axioms RadiusShorten.Grouped.Design.income_nonpos
