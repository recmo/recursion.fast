import PackedBEEPStep

namespace Packed674.BEEP
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open ProbePath
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

variable {m n k : Nat} (D : Fin n ↪ E2) (d A : Nat)

theorem step_clear (c g : Nat) (tail : ProbePath m (k+1)) (s : State n (m+2))
    (r r' : RoundData) (a b : FE2) (v : Fin (1*(m+2)+2) → E2)
    (pair : (a.toE2,b.toE2) = (v 0,v 1)) (fresh : List Check)
    (added : r'.cs = advance r.cs a b r.advice ++ fresh)
    (new : ∀ i, readIn fresh (packProbes m 1 (Fin.tail (Fin.tail v)) i))
    (inv : safe D d (A-1) s r.cs)
    (ready : prepared D d A s r (.step 1 c g tail : ProbePath (m+1) k))
    (clear : v ∉ stepWindow D d A c g tail s r) :
    safe D d (A+1-1) (shift D d A s r a b) r'.cs ∧
    prepared D d (A+1) (shift D d A s r a b) r' tail := by
  rw [stepWindow,dite_eq_left ready,mem_window,combineFields,← pair] at clear
  obtain ⟨avoid,good⟩ := transition_clear _ _ _ _ _ clear
  constructor
  · rw [Nat.add_sub_cancel,added]
    exact safe_step D d A s r a b fresh inv avoid
  refine ⟨probeShift ready.choose (packProbes m 1 (Fin.tail (Fin.tail v))),good,?_⟩
  exact readAt_next (r := r) (r' := r') (z := ready.choose)
    (w := packProbes m 1 (Fin.tail (Fin.tail v))) added ready.choose_spec.2 new

theorem final_clear (k c : Nat) (s : State n (m+1)) (r : RoundData)
    (a b : FE2) (v : Fin 2 → E2) (pair : (a.toE2,b.toE2) = (v 0,v 1))
    (inv : safe D d (A-1) s r.cs)
    (ready : prepared D d A s r (.last c : ProbePath m k))
    (clear : v ∉ finalWindow D d A k c s r) :
    safe D d A (shift D d A s r a b) (advance r.cs a b r.advice) := by
  rw [finalWindow,ite_eq_left ready,mem_window] at clear
  simp only [← pair] at clear
  simpa only [List.append_nil] using safe_step D d A s r a b [] inv clear

theorem seed_clear {l : Fin 3} (x : Adaptive.DensePruning.Position l → Word)
    (s : State (univ.image x).card 4) (r : RoundData) (v : Fin 30 → E2)
    (read : ∀ i, readAt r (packProbes 3 6 v i)) (clear : v ∉ seedWindow x s.word A) :
    prepared (Machine.Charts.domain x) (Recovery.degree l) A s r (path l) := by
  rw [seedWindow,mem_window] at clear
  exact ⟨_,clear,read⟩

theorem close (s : State n 0) (cs : List Check) (P : Tup E2 0)
    (inv : safe D d A s cs) (deg : DegLE d P) (enough : A ≤ (agree D P s.word).card)
    (holds : passes cs P) (claim : s.weight P = s.claim) :
    ¬s.reject P := by
  intro h
  exact inv P deg enough ⟨h,holds⟩ claim

end
end Packed674.BEEP
