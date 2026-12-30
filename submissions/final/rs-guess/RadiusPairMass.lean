import RadiusAssemble

namespace RadiusShorten
open Finset RadiusHistory.Deletion
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {t : ℕ}

def pairMass (e : ℝ) (q : ℕ → ℝ) : History ι → ℝ
  | [] => e ^ Fintype.card ι
  | s::xs => pairMass e q xs * (q xs.length / e) ^ (twice xs s).card

def partialWeight (q : Fin t → ℝ) (pat : ι → FirstPair t) (xs : History ι) (j : ι) :=
  if 1 < count xs j then pairWeight q (pat j) else emptyMass q

variable {pat : ι → FirstPair t} {q : ℕ → ℝ} {e : ℝ}
  {xs : History ι} {s : Finset ι}

omit [Fintype ι] in
theorem Records.update (h : Records pat (s::xs)) (he : e ≠ 0)
    (mass : emptyMass (fun i : Fin t => q i.val) = e) (j : ι) :
    partialWeight (fun i => q i.val) pat (s::xs) j =
      partialWeight (fun i => q i.val) pat xs j *
        (if j ∈ twice xs s then q xs.length / e else 1) := by
  unfold partialWeight
  rw [count,mass]
  by_cases hit : j ∈ twice xs s
  · obtain ⟨mem,eq⟩ := mem_filter.mp hit
    have second := (h.last j).1.mpr ⟨mem,eq⟩
    have p : pairWeight (fun i => q i.val) (pat j) = q xs.length := by
      cases h' : pat j with
      | none => simp [h',secondAt] at second
      | some ij =>
        rw [h'] at second
        exact congrArg q (show ij.1.val = xs.length from second)
    simp [mem,eq,p,hit,mul_div_cancel₀ _ he]
  · have same : (1 < count xs j + if j ∈ s then 1 else 0) ↔ 1 < count xs j := by
      simp only [twice,mem_filter,not_and] at hit
      split
      · have := hit (by assumption)
        omega
      · omega
    simp [same,hit]

theorem Records.product (h : Records pat xs) (he : e ≠ 0)
    (mass : emptyMass (fun i : Fin t => q i.val) = e) :
    ∏ j, partialWeight (fun i => q i.val) pat xs j = pairMass e q xs := by
  induction xs with
  | nil => simp [pairMass,partialWeight,count,mass]
  | cons s xs ih =>
    simp_rw [h.update he mass]
    rw [prod_mul_distrib,ih h.prior,pairMass,← prod_filter]
    simp [div_pow]

theorem Records.weight (h : Records pat xs) (len : xs.length = t)
    (he : e ≠ 0) (mass : emptyMass (fun i : Fin t => q i.val) = e) :
    patternWeight (fun i => q i.val) pat = pairMass e q xs := by
  rw [← h.product he mass]
  apply prod_congr rfl
  intro j _
  unfold partialWeight
  split
  · rfl
  · rename_i few
    cases hp : pat j with
    | none => rfl
    | some ij =>
      have lt : ij.1.val < xs.length := len.symm ▸ ij.1.isLt
      have ev := (h j ij.1.val lt).1.mp (by rw [hp]; rfl)
      exact (few (fires_bound ev).2).elim

def Large (R : Rates) (v : ℕ → Terms) (e : ℝ) (q : ℕ → ℝ) (xs : History ι) :=
  ∃ amount, Ledger R v xs 1 amount ∧ (2:ℝ)^280 ≤ pairMass e q xs * amount

end
end RadiusShorten
#print axioms RadiusShorten.Records.weight
