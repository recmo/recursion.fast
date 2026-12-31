import OpeningTrace76PulseAssigned
import OpeningTrace76Plan

namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open Opening76Domain (Ordinary fields)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
attribute [local irreducible] gridSpan Columns14.Internal.schedule

theorem round_range (l : Layer) (j : Fin 4) :
    blockIndex l ≤ atRound l j ∧ atRound l j ≤ blockIndex l + (if l == .first then 13 else 15) := by
  cases l <;> fin_cases j <;> decide +kernel

theorem round_unique {l k : Layer} {i j : Fin 4} (eq : atRound l i = atRound k j) :
    (l,i) = (k,j) := by
  have a := round_range l i
  have b := round_range k j
  have same : l = k := by
    cases l <;> cases k <;> first | rfl |
      simp only [blockIndex,seedIndex] at a b; split_ifs at a b <;> omega
  subst k
  unfold atRound at eq
  have he := Nat.add_left_cancel eq
  have inj (n : Nat) (hn : n = 13 ∨ n = 15) : Function.Injective ![0,6,11,n] := by
    rcases hn with rfl|rfl <;> intro i j h <;> fin_cases i <;> fin_cases j <;> first | rfl | cases h
  have hi := inj _ (by split <;> simp) he
  rw [hi]

theorem round_separate (l : Layer) (j : Fin 4) :
    37+gridSpan < atRound l j ∧ (∀ k, atRound l j ≠ seedIndex k) ∧
      atRound l j ≠ drawIndex .first+3 ∧ atRound l j ≠ drawIndex .middle+3 := by
  have h := round_range l j
  cases l <;> simp only [drawIndex,seedIndex,blockIndex,beq_self_eq_true,ite_true] at h ⊢
  all_goals try split_ifs at h
  all_goals refine ⟨by omega,?_,by omega,by omega⟩
  all_goals intro k; cases k <;> dsimp only <;> omega

open Opening76Domain
open Lvm6.Balanced.Table

attribute [local irreducible] keys maskLimit
abbrev RoundTests := ∀ u : Assignment keys, Fin (maskLimit u) →
  Log → ByteArray → Log → Layer → Fin 4 → Ordinary

def roundEvents (tests : RoundTests) : Events := fun u i pre q t =>
  if h : ∃ z : Layer × Fin 4, t.length = atRound z.1 z.2 then
    tests u i pre q t h.choose.1 h.choose.2
  else skip

theorem round_fixed (vk : Digest) (temp : DynamicMatrix.Template) (grid : GridSource)
    (tests : RoundTests) (u : Assignment keys) (i : Fin (maskLimit u))
    (pre : Log) (q : ByteArray) (t : Log) (l : Layer) (j : Fin 4)
    (n : t.length = atRound l j) (large : 40 < q.size) (even : q.size % 8 = 0) :
    issue (frontEvents vk temp grid (seedEvents (switchEvents vk temp (roundEvents tests))))
      u i pre q t = (tests u i pre q t l j).val := by
  obtain ⟨after,ns,na,nb⟩ := round_separate l j
  have found : ∃ z : Layer × Fin 4, t.length = atRound z.1 z.2 := ⟨(l,j),n⟩
  have read : found.choose = (l,j) := round_unique (found.choose_spec.symm.trans n)
  have hit : Opening76Domain.base (frontEvents vk temp grid (seedEvents (switchEvents vk temp (roundEvents tests))))
      u i pre q t = (tests u i pre q t l j).val := by
    rw [Opening76Domain.base,ite_eq_left (Opening76Domain.aligned even),frontEvents,
      ite_eq_right (by omega),ite_eq_right (by omega),seedEvents,ite_eq_right (n.symm ▸ ns .first),
      ite_eq_right (n.symm ▸ ns .middle),ite_eq_right (n.symm ▸ ns .last),switchEvents,
      ite_eq_right (n.symm ▸ na),ite_eq_right (n.symm ▸ nb),roundEvents,dite_eq_left found,read]
  unfold issue
  split
  · rw [Route.overlay,ite_eq_right (not_le_of_gt large),hit]
  · exact hit

end
end Trial.Entry.Opening.Trace.Route
