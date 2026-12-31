import OpeningTrace76Hits

-- Adapt SharedLate with a prefix-only root decoder.
section ScopeRecoveredRetro

namespace Packed674.Opening76Bank
open Opening76Ledger
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open RecursionFast Lvm.Bip Multiproof.TruncatedMerkle Machine Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 7000

-- Recover a root from the exposed prefix and the request, never from
-- future answers. Each prior passing draw contributes one target here.
abbrev Roots := Layer → Log → ByteArray → Digest

def target (roots : Roots) (l : Layer) : _root_.Trial.Entry.Opening.Trace.Late.Target := fun L i j =>
  if hj : j < L.length then
    let pre := L.take j
    let root := roots l pre L[j].1
    canonical l (frozenPrefix pre root) root i
  else none

variable (roots : Roots)

def charge (L : Log) (q : ByteArray) : Finset Digest :=
  match classify q with
  | some (_,t,d,j,w) =>
    if h : t < 3 ∧ w < 31 then
      let k : Fin 3 := ⟨t,h.1⟩
      let i := 2^d+j
      if i ∈ _root_.Trial.Entry.Opening.Trace.Late.band (tree k) then
        satisfying fun a => trimMchg (width (tree k) i) a ∈ _root_.Trial.Entry.Opening.Trace.Late.pool (tree k) (target roots (tree k)) L i
      else ∅
    else ∅
  | none => ∅

def retro (L : Log) : Prop :=
  ∃ t, ∃ h : t < L.length, 0 < t ∧ L[t].2 ∈ charge roots (L.take t) L[t].1

variable {L pre tail : Log} {q : ByteArray} {a : Digest}

theorem retro_of_charge (eq : L = (pre ++ [(q,a)]) ++ tail) (ne : pre ≠ [])
    (mem : a ∈ charge roots pre q) : retro roots L := by
  subst L
  have ht : pre.length < (pre ++ [(q,a)]).length := by simp
  refine ⟨pre.length,by simp,List.length_pos_iff.mpr ne,?_⟩
  rwa [List.take_append_of_le_length ht.le,List.getElem_append_left ht,
    List.take_left,List.getElem_concat_length rfl]

theorem retro_last (safe : ¬retro roots L) (bad : retro roots (L ++ [(q,a)])) : a ∈ charge roots L q := by
  obtain ⟨t,ht,pos,mem⟩ := bad
  have len : (L ++ [(q,a)]).length = L.length + 1 := by simp
  by_cases lt : t < L.length
  · rw [List.take_append_of_le_length lt.le,List.getElem_append_left lt] at mem
    exact (safe ⟨t,lt,pos,mem⟩).elim
  have : t = L.length := by omega
  subst t
  rwa [List.take_left,List.getElem_concat_length rfl] at mem

theorem retro_bound (safe : ¬retro roots L) :
    ((satisfying fun a => retro roots (L ++ [(q,a)])).card : ℝ≥0) ≤ ((charge roots L q).card : ℝ≥0) := by
  exact Nat.cast_le.mpr (card_le_card fun a ha => retro_last roots safe ((mem_satisfying _ a).mp ha))

end
end Packed674.Opening76Bank

end ScopeRecoveredRetro

section ScopeRecoveredRetroLaw

namespace Packed674.Opening76Bank
open Opening76Ledger
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm.FS Lvm.Bip Multiproof.TruncatedMerkle Machine Machine.Chain BEEP Layer Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 7000

theorem retro_law (roots : Roots) : Opening76Ledger.RetroLaw (retro roots) where
  empty := by rintro ⟨t,h,_⟩; simp at h
  first := by
    rintro q a ⟨t,h,pos,_⟩
    simp only [List.length_singleton] at h
    omega
  step := by
    intro L q _ _ _ safe _
    refine (retro_bound roots safe).trans ?_
    unfold charge Opening76Ledger.retroUnits
    cases he : classify q with
    | none => simp
    | some info =>
      obtain ⟨b,t,d,j,w⟩ := info
      simp only
      split
      next h =>
        rw [ite_eq_left h.2]
        split
        next hi =>
          simpa only [Nat.cast_ofNat] using
            (_root_.Trial.Entry.Opening.Trace.Late.pool_rate (L := L) (target roots (tree ⟨t,h.1⟩)) hi)
        next => simp
      next => simp

end
end Packed674.Opening76Bank

end ScopeRecoveredRetroLaw
