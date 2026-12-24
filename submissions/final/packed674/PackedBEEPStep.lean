import PackedBEEPWindows

namespace Packed674.BEEP
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open ProbePath
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

-- The claim and the word are fixed before the next field challenge.
-- The round data also fixes every current probe and its advice.
structure State (n m : Nat) where
  word : Wd E2 n m
  weight : Tup E2 m →ₗ[E2] E2
  claim : E2
  reject : Tup E2 m → Prop

variable {m n k : Nat} (D : Fin n ↪ E2) (d A : Nat)

def shift (s : State n (m+1)) (r : RoundData) (a b : FE2) : State n m :=
  ⟨foldQ D a.toE2 b.toE2 s.word,foldFn s.weight a.toE2,
    r.next s.claim (a.toE2,b.toE2),pullT D s.word A d a.toE2 b.toE2 s.reject⟩

def safe (s : State n m) (cs : List Check) : Prop :=
  invariant D s.word s.weight s.claim A d s.reject cs

def loss (s : State n (m+1)) (r : RoundData) :=
  roundLoss D s.word s.weight s.claim A d s.reject r

def prepared (s : State n (m+1)) (r : RoundData) (p : ProbePath m k) : Prop :=
  ∃ z : ProbeVector m k, z ∉ bad D d p s.word A ∧ ∀ i, readAt r (z i)

def nextBad (s : State n (m+2)) (tail : ProbePath m (k+1)) (t : ChallengePair) :=
  bad D d tail (foldQ D t.1 t.2 s.word) (A+1)

def stepWindow (c g : Nat) (tail : ProbePath m (k+1)) (s : State n (m+2))
    (r : RoundData) : Finset (Fin (1*(m+2)+2) → E2) :=
  if h : prepared D d A s r (.step 1 c g tail : ProbePath (m+1) k) then
    window (combineFields (packProbes m 1))
      (transitionLoss (nextBad D d A s tail) (loss D d A s r) h.choose)
  else ∅

theorem step_card (c g : Nat) (tail : ProbePath m (k+1)) (s : State n (m+2))
    (r : RoundData) :
    (stepWindow D d A c g tail s r).card * 2^128 ≤ (c+2+g)*(2^128)^(1*(m+2)+2) := by
  unfold stepWindow
  split
  next h =>
    obtain ⟨good,reads⟩ := h.choose_spec
    change h.choose ∉ riskyStep D s.word A d (cutoff c) (nextBad D d A s tail) (reserve g) at good
    refine combined_card _ _ _ (pack_inj m 1) (pack_card m 1).symm _ ?_
    have rate := transition_rate D s.word A d (cutoff c) (nextBad D d A s tail) (reserve g)
      s.weight s.claim s.reject r good reads
    refine rate.trans (le_of_eq ?_)
    have eq : ((cutoff c : Nat) : ℝ≥0) / 2^256 = reserve (c+2) := by
      rw [cutoff,reserve,Nat.cast_mul,card_E2,Nat.cast_pow,Nat.cast_ofNat,
        div_eq_div_iff (by positivity) (by positivity)]
      rw [mul_assoc,← pow_add]
    rw [eq,reserve,reserve,reserve,← add_div,← Nat.cast_add]
  next => simp

theorem mem_window {n : Nat} {α : Type} (proj : (Fin n → E2) → α) (bad : Finset α) (x : Fin n → E2) :
    x ∈ window proj bad ↔ proj x ∈ bad := by simp only [window,mem_filter,mem_univ,true_and]

def finalWindow (k c : Nat) (s : State n (m+1)) (r : RoundData) : Finset (Fin 2 → E2) :=
  if prepared D d A s r (.last c : ProbePath m k) then
    window (fun x : Fin 2 → E2 => (x 0,x 1)) (loss D d A s r)
  else ∅

theorem final_card (k c : Nat) (s : State n (m+1)) (r : RoundData) :
    (finalWindow D d A k c s r).card * 2^128 ≤ (c+2)*(2^128)^2 := by
  unfold finalWindow
  split
  next h =>
    obtain ⟨z,good,reads⟩ := h
    rw [bad] at good
    have low : (loss D d A s r).card ≤ cutoff c :=
      (safe_loss D s.word A d good reads).le
    have sub : (window (fun x : Fin 2 → E2 => (x 0,x 1)) (loss D d A s r)).card ≤
        (loss D d A s r).card := by
      refine card_le_card_of_injOn (fun x : Fin 2 → E2 => (x 0,x 1))
        (fun x hx => (mem_window _ _ _).mp hx) ?_
      intro x _ y _ he
      funext i
      fin_cases i
      · exact (Prod.mk.inj he).1
      · exact (Prod.mk.inj he).2
    exact (Nat.mul_le_mul_right _ (sub.trans low)).trans (by rw [cutoff,card_E2,sq,mul_assoc])
  next => simp

theorem safe_step (s : State n (m+1)) (r : RoundData) (a b : FE2) (fresh : List Check)
    (start : safe D d (A-1) s r.cs)
    (clear : (a.toE2,b.toE2) ∉ loss D d A s r) :
    safe D d A (shift D d A s r a b) (advance r.cs a b r.advice ++ fresh) := by
  unfold safe at start
  rw [loss,roundLoss,ite_eq_left start] at clear
  have inv := step_good D s.word s.weight s.claim A d s.reject r a b
    (fun h => clear (mem_filter.mpr ⟨mem_univ _,h⟩))
  intro P hd ha hp
  exact inv P hd ha ⟨hp.1,((passes_append _ _ _).mp hp.2).1⟩

end
end Packed674.BEEP
