import RadiusGroupCover

namespace RadiusCollect.Greedy
noncomputable section

/-- Check consecutive closed intervals between two prescribed limits.
The endpoints enter the kernel directly as natural number literals. -/
def scan (p : ℕ → ℕ → Bool) (l h : ℕ) (xs : List ℕ) :=
  xs.foldr (fun m next a => p a m && next m) (fun a => p a h) l

def Checked (qs : List RadiusCollect.Task) (i l h : ℕ) :=
  ∀ q : RadiusCollect.Task, qs[i]? = some q → q.coveredBy l h

variable {qs : List RadiusCollect.Task} {i l m h : ℕ}

theorem glue (u : Checked qs i l m) (v : Checked qs i m h) : Checked qs i l h := by
  intro q hq y hl hh
  rcases le_total y (coord m) with a|a
  · exact u q hq y hl a
  · exact v q hq y a hh

theorem scan_sound (p : ℕ → ℕ → Bool)
    (ok : ∀ a b, p a b = true → ∀ q : RadiusCollect.Task, qs[i]? = some q → q.localCell a b)
    (xs : List ℕ) (pass : scan p l h xs = true) : Checked qs i l h := by
  have one (a b : ℕ) (yes : p a b = true) : Checked qs i a b := by
    intro q hq y hl hh
    obtain ⟨c,left,right,valid⟩ := ok a b yes q hq
    exact ⟨c,left.trans_le hl,hh.trans_eq right.symm,valid⟩
  induction xs generalizing l with
  | nil => exact one l h pass
  | cons a xs ih =>
    change p l a && scan p a h xs = true at pass
    obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp pass
    exact glue (one _ _ u) (ih v)

theorem covered (n : ℕ) (len : qs.length = n)
    (all : ∀ i ∈ List.range n, Checked qs i l h)
    (q : RadiusCollect.Task) (mem : q ∈ qs) : q.coveredBy l h := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  exact all i (List.mem_range.mpr (hi.trans_eq len)) q (by rw [List.getElem?_eq_getElem hi,eq])

end
end RadiusCollect.Greedy
#print axioms RadiusCollect.Greedy.scan_sound
