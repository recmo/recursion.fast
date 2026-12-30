import RadiusRepeat
import RadiusTrace

namespace RadiusShorten
open Finset RadiusHistory.Deletion
open scoped Classical
noncomputable section

variable {ι : Type} {t : ℕ}

def fires (r : ℕ) (j : ι) : History ι → ℕ → Prop
  | [], _ => False
  | s::xs, i => fires r j xs i ∨ (i = xs.length ∧ j ∈ s ∧ count xs j = r)

theorem fires_bound {r i : ℕ} {j : ι} {xs : History ι} (h : fires r j xs i) :
    i < xs.length ∧ r < count xs j := by
  induction xs with
  | nil => simp [fires] at h
  | cons s xs ih =>
    rw [fires] at h
    rw [List.length_cons,count]
    rcases h with old | ⟨rfl,mem,eq⟩
    · have := ih old
      omega
    · rw [ite_eq_left mem,eq]
      omega

theorem fires_unique {r i l : ℕ} {j : ι} {xs : History ι}
    (hi : fires r j xs i) (hl : fires r j xs l) : i = l := by
  induction xs with
  | nil => simp [fires] at hi
  | cons s xs ih =>
    rw [fires] at hi hl
    rcases hi with a | ⟨rfl,_,a⟩ <;> rcases hl with b | ⟨b,_,h⟩
    · exact ih a b
    · have := fires_bound a; omega
    · have := fires_bound b; omega
    · exact b.symm

theorem fires_exists {r : ℕ} {j : ι} {xs : History ι} (h : r < count xs j) :
    ∃ i, fires r j xs i := by
  induction xs with
  | nil => simp [count] at h
  | cons s xs ih =>
    rw [count] at h
    by_cases old : r < count xs j
    · obtain ⟨i,hi⟩ := ih old
      exact ⟨i,by rw [fires]; exact Or.inl hi⟩
    split at h
    · exact ⟨xs.length,by rw [fires]; exact Or.inr ⟨rfl,by assumption,by omega⟩⟩
    · omega

theorem earlier {j : ι} {xs : History ι} {i : ℕ} (h : fires 1 j xs i) :
    ∃ l < i, fires 0 j xs l := by
  induction xs with
  | nil => simp [fires] at h
  | cons s xs ih =>
    rw [fires] at h
    rcases h with old | ⟨rfl,_,eq⟩
    · obtain ⟨l,lt,hl⟩ := ih old
      exact ⟨l,lt,by rw [fires]; exact Or.inl hl⟩
    obtain ⟨l,hl⟩ := fires_exists (show 0 < count xs j by omega)
    exact ⟨l,(fires_bound hl).1,by rw [fires]; exact Or.inl hl⟩

def secondAt : FirstPair t → ℕ → Prop
  | none, _ => False
  | some ij, i => ij.1.val = i

def firstAt : FirstPair t → ℕ → Prop
  | none, _ => False
  | some ij, i => ij.2.val = i

def Records (pat : ι → FirstPair t) (xs : History ι) :=
  ∀ j i, i < xs.length →
    (secondAt (pat j) i ↔ fires 1 j xs i) ∧
    (firstAt (pat j) i ↔ pat j ≠ none ∧ fires 0 j xs i)

theorem record (xs : History ι) (len : xs.length = t) :
    ∃ pat : ι → FirstPair t, Records pat xs := by
  suffices ∀ j, ∃ p : FirstPair t, ∀ i, i < xs.length →
      (secondAt p i ↔ fires 1 j xs i) ∧ (firstAt p i ↔ p ≠ none ∧ fires 0 j xs i) by
    choose pat hp using this
    exact ⟨pat,hp⟩
  intro j
  by_cases h : 1 < count xs j
  · obtain ⟨i,hi⟩ := fires_exists h
    obtain ⟨l,lt,hl⟩ := earlier hi
    refine ⟨some ⟨⟨i,len ▸ (fires_bound hi).1⟩,⟨l,lt⟩⟩,fun a _ => ?_⟩
    simp only [secondAt,firstAt,ne_eq,reduceCtorEq,not_false_eq_true,true_and]
    exact ⟨⟨fun e => e ▸ hi,fires_unique hi⟩,⟨fun e => e ▸ hl,fires_unique hl⟩⟩
  · refine ⟨none,fun i _ => ?_⟩
    have no : ¬ fires 1 j xs i := fun hi => h (fires_bound hi).2
    simp [no,secondAt,firstAt]

variable {pat : ι → FirstPair t} {xs : History ι} {s : Finset ι}

theorem Records.prior (h : Records pat (s::xs)) : Records pat xs := by
  intro j i hi
  simpa [fires,hi.ne] using h j i (by simp; omega)

theorem Records.last (h : Records pat (s::xs)) (j : ι) :
    (secondAt (pat j) xs.length ↔ j ∈ s ∧ count xs j = 1) ∧
    (firstAt (pat j) xs.length ↔ pat j ≠ none ∧ j ∈ s ∧ count xs j = 0) := by
  have no (r : ℕ) : ¬ fires r j xs xs.length := fun e => lt_irrefl _ (fires_bound e).1
  simpa [fires,no] using h j xs.length (by simp)

theorem Records.paired (h : Records pat xs) {j : ι} (seen : 1 < count xs j) :
    pat j ≠ none := by
  obtain ⟨i,hi⟩ := fires_exists seen
  have e := (h j i (fires_bound hi).1).1.mpr hi
  intro eq
  simp [eq,secondAt] at e

end
end RadiusShorten
#print axioms RadiusShorten.record
