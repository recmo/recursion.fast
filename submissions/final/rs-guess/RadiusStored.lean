import RadiusLedger

namespace RadiusShorten
open Finset RadiusHistory.Deletion
open scoped Classical
noncomputable section

variable {α ι V F : Type} {t k : ℕ}

def kept (s : α → Finset ι) (a : α) (xs : List α) :=
  if a ∈ xs then ∅ else s a

def Stores (pat : ι → FirstPair t) (s : α → Finset ι) (f : α → Fin k → V)
    (xs : List α) (b : ι → Fin k → V) :=
  ∀ j, pat j ≠ none → 0 < count (retain s xs) j →
    ∃ a ∈ xs, j ∈ s a ∧ b j = f a

variable {pat : ι → FirstPair t} {s : α → Finset ι} {f : α → Fin k → V}
  {xs : List α} {a : α} {b : ι → Fin k → V}

theorem mem_kept {j : ι} (h : j ∈ kept s a xs) : a ∉ xs ∧ j ∈ s a := by
  by_cases e : a ∈ xs <;> simp_all [kept]

variable [Fintype ι]

theorem Stores.next (old : Stores pat s f xs b)
    (h : Records pat (kept s a xs :: retain s xs)) (v : ℕ → Terms) :
    Stores pat s f (a::xs) (updateFirst b (issue v pat (retain s xs).length) (f a)) := by
  intro j hp pos
  change 0 < count (kept s a xs :: retain s xs) j at pos
  rw [count] at pos
  unfold updateFirst
  change (∃ u ∈ a::xs, j ∈ s u ∧
    (if firstAt (pat j) (retain s xs).length then f a else b j) = f u)
  rw [(h.last j).2]
  split
  · rename_i hit
    exact ⟨a,List.mem_cons_self,(mem_kept hit.2.1).2,rfl⟩
  · rename_i no
    have earlier : 0 < count (retain s xs) j := by
      split at pos
      · rename_i hj
        exact Nat.pos_of_ne_zero (fun e => no ⟨hp,hj,e⟩)
      · omega
    obtain ⟨u,hu,hj,e⟩ := old j hp earlier
    exact ⟨u,List.mem_cons_of_mem _ hu,hj,e⟩

variable [Field F] [AddCommGroup V] [Module F V] {x : ι → F}

structure Agrees (x : ι → F) (s : α → Finset ι) (f : α → Fin k → V) : Prop where
  inj : Function.Injective f
  distinct : Set.InjOn x {j | ∃ u, j ∈ s u}
  common : ∀ a u j, j ∈ s a → j ∈ s u → vectorEval (f a) (x j) = vectorEval (f u) (x j)

omit [Fintype ι] in
theorem Stores.matching (old : Stores pat s f xs b)
    (h : Records pat (kept s a xs :: retain s xs)) (ok : Agrees x s f)
    {j : ι} (hit : j ∈ kept s a xs) (pos : 0 < count (retain s xs) j) :
    f a ≠ b j ∧ vectorEval (f a) (x j) = vectorEval (b j) (x j) := by
  have hp := h.paired (j:=j) (by rw [count,ite_eq_left hit]; omega)
  obtain ⟨u,hu,hj,e⟩ := old j hp pos
  rw [e]
  exact ⟨fun eq => (mem_kept hit).1 ((ok.inj eq).symm ▸ hu),ok.common a u j (mem_kept hit).2 hj⟩

theorem Stores.distinct (old : Stores pat s f xs b)
    (h : Records pat (kept s a xs :: retain s xs)) (ok : Agrees x s f)
    (v : ℕ → Terms) :
    Set.InjOn x (exposed pat (retain s xs).length ∪
      (issue v pat (retain s xs).length).fresh.toFinset : Finset ι) := by
  apply ok.distinct.mono
  intro j hj
  rw [h.fresh_eq] at hj
  rcases mem_union.mp hj with seen | now
  · have pos := (h.prior.seen j).mp seen
    obtain ⟨u,_,e,_⟩ := old j (h.prior.paired pos) (by omega)
    exact ⟨u,e⟩
  · exact ⟨a,(mem_kept (mem_filter.mp now).1).2⟩

end
end RadiusShorten
#print axioms RadiusShorten.Stores.matching
