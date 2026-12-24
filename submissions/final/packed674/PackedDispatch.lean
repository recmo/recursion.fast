import PackedHistory
import PackedBEEPSequence

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot LeanVM.Parameters
open Future
open scoped Classical
noncomputable section
set_option maxRecDepth 6000

abbrev Dispatch := Log → ByteArray → Log → Test

def demands (f : Dispatch) : Demand := fun pre q t =>
  -- Only terminal transcript queries may reserve terminal test capital.
  -- In particular, an absent history must not trigger the grid fallback.
  t = if q.size = 69 ∨ q.size = 261 then Test.skip
      else if Chain pre q then f pre q (history pre q) else Test.skip

variable {L t : Log} {q : ByteArray} {a : Digest}

theorem History.prefix (h : History L q t) (clean : ¬FullBad L)
    {pre tail : Log} (eq : L = (pre ++ [(q,a)]) ++ tail) : History pre q t := by
  subst L
  have hp := h.earlier clean pre.length (by simp)
    (by simp) pre.length le_rfl
  simpa only [List.append_assoc,List.take_left] using hp

theorem History.issued (h : History L q t) (clean : ¬FullBad L) (f : Dispatch)
    {pre tail : Log} (eq : L = (pre ++ [(q,a)]) ++ tail)
    (size : q.size ≠ 69 ∧ q.size ≠ 261) :
    pre ≠ [] ∧ (schedule (demands f)).issue pre q = (f pre q t).run := by
  have hp := h.prefix clean eq
  subst L
  have ok := not_fullBad_of_append (not_fullBad_of_append clean)
  refine ⟨hp.ne,schedule_issues ?_ hp.chain ok⟩
  have e : demands f pre q (f pre q t) := by
    unfold demands
    rw [hp.canonical ok,ite_eq_right (not_or.mpr size),ite_eq_left hp.chain]
  exact ⟨e,fun _ e' => congrArg Test.run (Eq.trans e' (Eq.symm e))⟩

theorem History.fields {n : Nat} {s : BEEP.Segment (n+1)} (h : History L s.query t)
    (clean : ¬FullBad L) (f : Dispatch) (price : Nat) (bad : Finset (Fin (n+1) → E2))
    (size : s.query.size ≠ 69 ∧ s.query.size ≠ 261)
    (bound : bad.card * 2^128 ≤ price * (2^128)^(n+1))
    (fixed : ∀ pre tail, L = (pre ++ [(s.query,s.draw 0)]) ++ tail →
      (f pre s.query t).run = (Test.fields price bad bound).run) :
    s.Assigned L (schedule (demands f)) price bad := by
  intro pre tail eq
  obtain ⟨ne,issue⟩ := h.issued clean f eq size
  exact ⟨ne,issue.trans (fixed pre tail eq)⟩

end
end Packed674.Machine
