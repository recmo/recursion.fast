import OpeningTrace76Run

-- Adapt PackedBundle0341.stepWindow and step_clear to an empty fresh batch.
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Packed674 Packed674.BEEP
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open ProbePath
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {m n k : Nat} (D : Fin n ↪ E2) (d A : Nat)

def nextFixed (s : State n (m+2)) (tail : ProbePath m (k+0)) (t : ChallengePair) :=
  bad D d tail (foldQ D t.1 t.2 s.word) (A+1)

def fixedWindow (c g : Nat) (tail : ProbePath m (k+0)) (s : State n (m+2))
    (r : RoundData) : Finset (Fin (0*(m+2)+2) → E2) :=
  if h : prepared D d A s r (.step 0 c g tail : ProbePath (m+1) k) then
    window (combineFields (packProbes m 0))
      (transitionLoss (nextFixed D d A s tail) (loss D d A s r) h.choose)
  else ∅

theorem fixed_card (c g : Nat) (tail : ProbePath m (k+0)) (s : State n (m+2))
    (r : RoundData) :
    (fixedWindow D d A c g tail s r).card * 2^128 ≤ (c+2+g)*(2^128)^(0*(m+2)+2) := by
  unfold fixedWindow
  split
  next h =>
    obtain ⟨good,reads⟩ := h.choose_spec
    change h.choose ∉ riskyStep D s.word A d (cutoff c) (nextFixed D d A s tail) (reserve g) at good
    refine combined_card _ _ _ (pack_inj m 0) (pack_card m 0).symm _ ?_
    have rate := transition_rate D s.word A d (cutoff c) (nextFixed D d A s tail) (reserve g)
      s.weight s.claim s.reject r good reads
    refine rate.trans (le_of_eq ?_)
    have eq : ((cutoff c : Nat) : ℝ≥0) / 2^256 = reserve (c+2) := by
      rw [cutoff,reserve,Nat.cast_mul,card_E2,Nat.cast_pow,Nat.cast_ofNat,
        div_eq_div_iff (by positivity) (by positivity)]
      rw [mul_assoc,← pow_add]
    rw [eq,reserve,reserve,reserve,← add_div,← Nat.cast_add]
  next => simp

theorem fixed_clear (c g : Nat) (tail : ProbePath m (k+0)) (s : State n (m+2))
    (r r' : RoundData) (a b : FE2) (v : Fin (0*(m+2)+2) → E2)
    (pair : (a.toE2,b.toE2) = (v 0,v 1)) (fresh : List Check)
    (added : r'.cs = advance r.cs a b r.advice ++ fresh)
    (new : ∀ i, readIn fresh (packProbes m 0 (Fin.tail (Fin.tail v)) i))
    (inv : safe D d (A-1) s r.cs)
    (ready : prepared D d A s r (.step 0 c g tail : ProbePath (m+1) k))
    (clear : v ∉ fixedWindow D d A c g tail s r) :
    safe D d (A+1-1) (shift D d A s r a b) r'.cs ∧
    prepared D d (A+1) (shift D d A s r a b) r' tail := by
  rw [fixedWindow,dite_eq_left ready,mem_window,combineFields,← pair] at clear
  obtain ⟨avoid,good⟩ := transition_clear _ _ _ _ _ clear
  constructor
  · rw [Nat.add_sub_cancel,added]
    exact safe_step D d A s r a b fresh inv avoid
  refine ⟨probeShift ready.choose (packProbes m 0 (Fin.tail (Fin.tail v))),good,?_⟩
  exact readAt_next (r := r) (r' := r') (z := ready.choose)
    (w := packProbes m 0 (Fin.tail (Fin.tail v))) added ready.choose_spec.2 new


end
end Trial.Entry.Opening.Trace
