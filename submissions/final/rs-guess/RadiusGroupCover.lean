import RadiusGroupJoin
import RadiusCover
import RadiusSite

namespace RadiusCollect
open RadiusCover RadiusShorten.Grouped
noncomputable section

abbrev coord := RadiusHistory.TiltFloor.coord

structure Task where
  plan : Plan
  dual : List ℕ
  site : ℝ → Data
  eta : ℝ

def Task.localCell (q : Task) (l h : ℕ) :=
  ∃ c : Cell, c.l = coord l ∧ c.h = coord h ∧ c.Valid q.plan q.dual q.site q.eta

def Task.coveredBy (q : Task) (l h : ℕ) :=
  ∀ y : ℝ, coord l ≤ y → y ≤ coord h →
    ∃ c : Cell, c.l ≤ y ∧ y ≤ c.h ∧ c.Valid q.plan q.dual q.site q.eta

def localCells (qs : List Task) (t : Tree) :=
  localProofs (fun l h i => ∀ q, qs[i]? = some q → q.localCell l h) t 0 (10^10)

theorem liftCells (qs : List Task) (t : Tree) (l h : ℕ)
    (test : localProofs (fun l h i => ∀ q, qs[i]? = some q → q.localCell l h) t l h) :
    localProofs (fun l h i => ∀ q, qs[i]? = some q → q.coveredBy l h) t l h := by
  have step (l h m : ℕ)
      (here : obligations (fun l h i => ∀ q, qs[i]? = some q → q.localCell l h) l h m) :
      obligations (fun l h i => ∀ q, qs[i]? = some q → q.coveredBy l h) l h m := by
    intro i hi q hq y lo high
    obtain ⟨c,left,right,valid⟩ := here i hi q hq
    exact ⟨c,left.trans_le lo,high.trans_eq right.symm,valid⟩
  induction t generalizing l h with
  | stop m => exact step _ _ m test
  | fork m a b ia ib =>
    rw [localProofs] at test ⊢
    exact ⟨step _ _ _ test.1,ia _ _ test.2.1,ib _ _ test.2.2⟩

theorem covered_task (qs : List Task) (t : Tree)
    (mask : covered t = 2^qs.length-1) (test : localCells qs t)
    (q : Task) (hq : q ∈ qs) : q.coveredBy 0 (10^10) := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hq
  have glue : ∀ l m h i : ℕ, l ≤ m → m ≤ h →
      (∀ a : Task, qs[i]? = some a → a.coveredBy l m) →
      (∀ a : Task, qs[i]? = some a → a.coveredBy m h) →
      ∀ a : Task, qs[i]? = some a → a.coveredBy l h := by
    intro l m h i _ _ left right a e y lo high
    rcases le_total y (coord m) with u|u
    · exact left a e y lo u
    · exact right a e y u high
  exact all_leaves (fun l h i => ∀ a : Task, qs[i]? = some a → a.coveredBy l h)
    glue t _ _ mask (liftCells qs t _ _ test) i hi q (by rw [List.getElem?_eq_getElem hi,eq])

end
end RadiusCollect
#print axioms RadiusCollect.covered_task
