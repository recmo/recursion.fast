import RadiusStored

namespace RadiusShorten
open Finset RadiusHistory.Deletion
open scoped Classical
noncomputable section

variable {α ι V F : Type} [Fintype ι] [Field F] [AddCommGroup V] [Module F V]
  {R : Rates} {x : ι → F} {s : α → Finset ι} {v : ℕ → Terms}
  {t : ℕ} {pat : ι → FirstPair t} {f : α → Fin R.p.k → V}

structure Prepared (R : Rates) (x : ι → F) (s : α → Finset ι) (v : ℕ → Terms)
    (t : ℕ) : Prop where
  size : ∀ a, (s a).card ≤ R.p.k+R.excess
  small : Fintype.card ι ≤ 12582912
  aux : ∀ row ∈ R.p.rows, AuxBound x univ row.j row.gap row.bits
  lower : ∀ i < t, 0 < i → (v i).lower R

theorem Prepared.restrict (ok : Prepared R x s v t) (E : Finset ι) :
    ∀ row ∈ R.p.rows, AuxBound x E row.j row.gap row.bits := by
  intro row mem D _ inj
  exact ok.aux row mem D (subset_univ _) inj

theorem prepend {xs : List α} {a : α} {b : ι → Fin R.p.k → V}
    (prep : Prepared R x s v t) (common : Agrees x s f)
    (old : Stores pat s f xs b) (h : Records pat (kept s a xs :: retain s xs))
    (index : (retain s xs).length < t) (positive : 0 < (retain s xs).length)
    {tail here : ℝ} (pos : 0 ≤ here)
    (cost : slotCost R (v (retain s xs).length) (busy (retain s xs)).card
      (kept s a xs ∩ busy (retain s xs)).card (twice (retain s xs) (kept s a xs)).card tail here)
    {rest : List (Round ι)}
    (future : Trace R x (updateFirst b (issue v pat (retain s xs).length) (f a))
      (exposed pat ((retain s xs).length+1)) rest tail) :
    Trace R x b (exposed pat (retain s xs).length)
      (issue v pat (retain s xs).length :: rest) here := by
  let n := (retain s xs).length
  have sub : kept s a xs ⊆ s a := fun _ e => (mem_kept e).2
  rw [← exposed_step v] at future
  refine Trace.step (f a) (prep.lower n index positive)
    (le_trans (card_le_card (Subset.trans inter_subset_left sub)) (prep.size a))
    ((card_le_univ _).trans prep.small) (prep.restrict _) inter_subset_right
    (old.distinct h common v) (issue_clean v pat n).1 (issue_clean v pat n).2
    ?_ ?_ pos (h.afford R v cost) future
  · intro j hj
    obtain ⟨hit,seen⟩ := mem_inter.mp hj
    exact (old.matching h common hit (lt_trans Nat.zero_lt_one ((h.prior.seen j).mp seen))).2
  · intro j hj
    obtain ⟨hit,eq⟩ := (h.last j).1.mp ((mem_issue v pat n j).mp hj)
    exact old.matching h common hit (by omega)

theorem assemble (prep : Prepared R x s v t) (common : Agrees x s f)
    (xs : List α) (len : xs.length ≤ t)
    (base : ∀ a, xs.getLast? = some a → f a = 0)
    (h : Records pat (retain s xs)) {tail start : ℝ}
    (bill : Ledger R v (retain s xs) tail start) :
    ∃ b, Stores pat s f xs b ∧ ∀ rest, Trace R x b (exposed pat xs.length) rest tail →
      Trace R x (0 : ι → Fin R.p.k → V) ∅ (plan v pat xs.length ++ rest) start := by
  induction xs generalizing tail with
  | nil =>
    simp [retain,Ledger] at bill
    exact ⟨0,by simp [Stores,retain,count],fun rest path => by
      simpa [plan,bill,exposed_zero] using path⟩
  | cons a xs ih =>
    change Records pat (kept s a xs :: retain s xs) at h
    change Ledger R v (kept s a xs :: retain s xs) tail start at bill
    rw [Ledger] at bill
    by_cases empty : xs = []
    · subst xs
      simp [retain] at bill
      refine ⟨0,?_,fun rest path => by simpa [bill,plan,exposed_one] using path⟩
      intro j _ pos
      have mem : j ∈ s a := by
        by_contra no
        simp [retain,count,no] at pos
      exact ⟨a,List.mem_cons_self,mem,(base a rfl).symm⟩
    have nonempty : retain s xs ≠ [] := by
      intro e
      exact empty (List.length_eq_zero_iff.mp (by rw [← retain_length s xs,e]; rfl))
    rw [ite_eq_right nonempty] at bill
    obtain ⟨here,pos,cost,prior⟩ := bill
    rw [List.length_cons] at len
    have prev : ∀ u, xs.getLast? = some u → f u = 0 := by
      intro u hu
      apply base u
      cases xs with
      | nil => contradiction
      | cons => exact hu
    obtain ⟨b,old,run⟩ := ih (by omega) prev h.prior prior
    refine ⟨_,old.next h v,?_⟩
    intro rest future
    have nz : xs.length ≠ 0 := fun e => empty (List.length_eq_zero_iff.mp e)
    rw [List.length_cons,plan,ite_eq_right nz,List.append_assoc,List.singleton_append]
    apply run
    rw [List.length_cons,← retain_length s xs] at future
    rw [← retain_length s xs]
    exact prepend prep common old h (by rw [retain_length]; omega)
      (by rw [retain_length]; omega) pos cost future

omit [Fintype ι] in
theorem Agrees.translate {k : ℕ} {g : α → Fin k → V} (ok : Agrees x s g)
    (origin : Fin k → V) : Agrees x s (fun a => g a - origin) := by
  refine ⟨fun _ _ h => ok.inj (sub_left_inj.mp h),ok.distinct,?_⟩
  intro a u j ha hu
  have shift (p : Fin k → V) :
      vectorEval (p-origin) (x j) = vectorEval p (x j) - vectorEval origin (x j) := by
    simp [vectorEval,smul_sub,sum_sub_distrib]
  rw [shift,shift,ok.common a u j ha hu]

theorem realize (prep : Prepared R x s v t) (common : Agrees x s f)
    (xs : List α) (len : xs.length = t)
    (h : Records pat (retain s xs)) {amount : ℝ}
    (bill : Ledger R v (retain s xs) 1 amount) :
    Trace R x (0 : ι → Fin R.p.k → V) ∅ (plan v pat t) amount := by
  let origin := (xs.getLast?.map f).getD 0
  have zero : ∀ a, xs.getLast? = some a → f a - origin = 0 := by
    intro a ha
    simp [origin,ha]
  obtain ⟨b,_,run⟩ := assemble prep (common.translate origin) xs len.le zero h bill
  simpa [len] using run [] (Trace.done b _)

end
end RadiusShorten
#print axioms RadiusShorten.realize
