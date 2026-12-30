import RadiusSchedule

namespace RadiusShorten
open Finset RadiusHistory.Deletion
open scoped Classical
noncomputable section

variable {ι α : Type} [Fintype ι]

def busy (xs : History ι) := univ.filter fun j => 1 < count xs j
def twice (xs : History ι) (s : Finset ι) := s.filter fun j => count xs j = 1

def slotCost (R : Rates) (v : Terms) (M L d : ℕ) (tail here : ℝ) :=
  let B := min R.p.k L
  let c := chargeFactor R.p.k L d R.rho R.factor tail
  (128*here)^U * 2^(if R.p.k ≤ L then v.loss*U else 0) ≤
    (2:ℝ)^(v.beta*(L-B)) * (mask ((v.r:ℝ)/v.d) B M * c)^U

def Ledger (R : Rates) (v : ℕ → Terms) : History ι → ℝ → ℝ → Prop
  | [], tail, start => start = tail
  | s::xs, tail, start => if xs = [] then start = tail else
    ∃ here, 0 ≤ here ∧ slotCost R (v xs.length) (busy xs).card (s ∩ busy xs).card
      (twice xs s).card tail here ∧ Ledger R v xs here start

omit [Fintype ι] in
theorem retain_length (s : α → Finset ι) (xs : List α) :
    (retain s xs).length = xs.length := by
  induction xs <;> simp_all [retain]

variable {t : ℕ} {pat : ι → FirstPair t} {xs : History ι} {s : Finset ι}

theorem Records.busy_eq (h : Records pat xs) : exposed pat xs.length = busy xs := by
  ext j
  simp [h.seen,busy]

theorem Records.fresh_eq (h : Records pat (s::xs)) (v : ℕ → Terms) :
    (issue v pat xs.length).fresh.toFinset = twice xs s := by
  ext j
  simp [mem_issue,(h.last j).1,twice]

theorem Records.afford (h : Records pat (s::xs)) (R : Rates) (v : ℕ → Terms)
    {tail here : ℝ}
    (paid : slotCost R (v xs.length) (busy xs).card (s ∩ busy xs).card
      (twice xs s).card tail here) :
    affordable R (issue v pat xs.length) (exposed pat xs.length)
      (s ∩ exposed pat xs.length) tail here := by
  have eq := congrArg Finset.card (h.fresh_eq v)
  rw [List.toFinset_card_of_nodup (issue_clean v pat xs.length).1] at eq
  unfold affordable
  rw [eq,h.prior.busy_eq]
  exact paid

end
end RadiusShorten
#print axioms RadiusShorten.Records.afford
