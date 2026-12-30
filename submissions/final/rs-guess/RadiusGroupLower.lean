import RadiusGroupSite

namespace RadiusShorten.Grouped
open RadiusHistory RadiusChord Finset
noncomputable section

structure Adjustment (ι : Type) where
  shape : ℤ
  z : ℝ
  p : ι → ℝ
  n : ι → ℝ

variable {α ι : Type} [Fintype α] [Fintype ι] (P : Maximum α ι)

def Adjustment.valid (d : Adjustment ι) := avg P.p d.p ≤ 0 ∧ avg P.p d.n ≤ 0

def quadraticSum {κ : Type} [Fintype κ] (u : κ → ℝ) (q : Quadratic)
    (z p n eta price : ℝ) :=
  let m := (∑ i, u i) / Fintype.card κ
  Fintype.card κ * (q.c+q.h*z^2) + (q.b-2*q.h*z) * (∑ i, u i) - q.h *
    (Fintype.card κ * (correction m z p n)^2 +
    (∑ i, (u i-m)^2) + eta * ∑ i, price * spread (u i))

def clipSite (s : RadiusChord.Shape) (rows : List Row) (g : Bid) (start r : ℕ)
    (d : Adjustment ι) (j : ι) :=
  let L := P.polynomial.law
  let q := choosePoly rows ((s.k:ℝ)/s.m) ((s.eta:ℝ)/1000) d.shape
  quadraticSum (fun i : Fin g.count => L.tail (start+i.val) r j)
    q d.z (d.p j) (d.n j) L.eta (L.price j)

variable {s : RadiusChord.Shape} {rows : List Row} (g : Bid) (start : ℕ)

theorem clip_lower (valid : ValidChoice s rows P) (size : P.m = s.m)
    (r : ℕ) (d : Adjustment ι) (ok : d.valid P)
    (b : Fin g.count → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    avg P.p (fun j => P.m *
      ((∑ i : Fin g.count, b i*P.polynomial.law.tail (start+i.val) r j) +
      c*clipSite P s rows g start r d j)) ≤ ∑ i : Fin g.count,
      Deletion.reward P (start+i.val) r s.k (b i) c := by
  let idx := fun i : Fin g.count => start+i.val
  let m := fun j => (∑ i, P.polynomial.law.tail (idx i) r j) /
    (Fintype.card (Fin g.count):ℝ)
  have mean (j : ι) : ∑ i, P.polynomial.law.tail (idx i) r j =
      Fintype.card (Fin g.count) * m j := by
    unfold m
    by_cases len : g.count = 0
    · have : IsEmpty (Fin g.count) := ⟨fun i => by have := i.isLt; omega⟩
      simp
    rw [Fintype.card_fin,mul_div_cancel₀ _ (by positivity)]
  exact Deletion.priced_group P valid size d.shape idx r b c hc m d.p d.n mean ok.1 ok.2 d.z

theorem site_lower (valid : ValidChoice s rows P) (size : P.m = s.m)
    (first second : Adjustment ι) (f rank : ℕ) (tail : ℤ)
    (hp : first.valid P) (hn : second.valid P)
    (c1 : 0 ≤ -biasedLog rank-scaledLog f) (c2 : 0 ≤ money (g.second s.k f)) :
    avg P.p (scoreSite g f tail P s.k rank start
      (clipSite P s rows g start 1 first) (clipSite P s rows g start 2 second)) ≤
      groupAmount (slotPay P s.k f rank) start g tail :=
  group_lower g f tail P s.k rank start _ _
    (clip_lower P g start valid size 1 first hp _ _ c1)
    (clip_lower P g start valid size 2 second hn _ _ c2)

end
end RadiusShorten.Grouped
#print axioms RadiusShorten.Grouped.site_lower
