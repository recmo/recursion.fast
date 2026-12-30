import RadiusBandRange

namespace RadiusHistory.Band
open Finset
noncomputable section

variable {β : Type}

def chain (lo hi : β → ℕ) (stop : ℕ) : ℕ → List β → Bool
  | start, [] => start == stop
  | start, b::bs => start == lo b && decide (lo b < hi b) && chain lo hi stop (hi b) bs

theorem cover {lo hi : β → ℕ} {stop start : ℕ} {x step : ℝ} {bs : List β}
    (ok : chain lo hi stop start bs = true) (low : start*step ≤ x)
    (high : x ≤ stop*step) (hs : 0 < step) (last : start < stop) :
    ∃ b ∈ bs, lo b * step ≤ x ∧ x ≤ hi b * step := by
  induction bs generalizing start with
  | nil =>
    simp only [chain,beq_iff_eq] at ok
    omega
  | cons b bs ih =>
    simp only [chain,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,_⟩,rest⟩ := ok
    rcases le_or_gt x (hi b * step) with h|h
    · exact ⟨b,List.mem_cons_self,low,h⟩
    have lt : hi b < stop := Nat.cast_lt.mp (lt_of_mul_lt_mul_right (h.trans_le high) hs.le)
    obtain ⟨c,hc,cl,ch⟩ := ih rest h.le lt
    exact ⟨c,List.mem_cons_of_mem _ hc,cl,ch⟩

structure Cut where
  index : ℕ
  threshold : ℕ
  low : Bool

def Cut.fits (c : Cut) (f : ℕ → ℝ) :=
  if c.low then f c.index ≤ c.threshold / (10^7:ℝ)
  else c.threshold / (10^7:ℝ) ≤ f c.index

variable {α ι : Type} [Fintype α] [Fintype ι] {s : α → Finset ι} {m A B : ℕ}

def tests (P : Peak s m A B Set.univ) (d : ℕ) (i : ℕ) :=
  avg P.main.p (if i = 0 then tilt (d/1000) P.y else P.main.polynomial.law.tail i 2)

def collisions (P : Peak s m A B Set.univ) := ∑ u, P.main.w u ^ 2

end
end RadiusHistory.Band
