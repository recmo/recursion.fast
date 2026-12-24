import PackedRaggedCanonical
import PackedLatePool

namespace Packed674.Binding
open RecursionFast Lvm.Bip Multiproof.TruncatedMerkle Machine Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

def charge (L : Log) (q : ByteArray) : Finset Digest :=
  match classify q with
  | some (_,t,d,j,w) =>
    if h : t < 3 ∧ w < 31 then
      let k : Fin 3 := ⟨t,h.1⟩
      let i := 2^d+j
      if i ∈ Packed674.Late.band (tree k) then
        satisfying fun a => trimMchg ((tree k).width i) a ∈ Packed674.Late.pool k (canonical (tree k)) L i
      else ∅
    else ∅
  | none => ∅

def retro (L : Log) : Prop :=
  ∃ t, ∃ h : t < L.length, 0 < t ∧ L[t].2 ∈ charge (L.take t) L[t].1

variable {L pre tail : Log} {q : ByteArray} {a : Digest}

theorem retro_of_charge (eq : L = (pre ++ [(q,a)]) ++ tail) (ne : pre ≠ [])
    (mem : a ∈ charge pre q) : retro L := by
  subst L
  have ht : pre.length < (pre ++ [(q,a)]).length := by simp
  refine ⟨pre.length,by simp,List.length_pos_iff.mpr ne,?_⟩
  rwa [List.take_append_of_le_length ht.le,List.getElem_append_left ht,
    List.take_left,List.getElem_concat_length rfl]

theorem retro_last (safe : ¬retro L) (bad : retro (L ++ [(q,a)])) : a ∈ charge L q := by
  obtain ⟨t,ht,pos,mem⟩ := bad
  have len : (L ++ [(q,a)]).length = L.length + 1 := by simp
  by_cases lt : t < L.length
  · rw [List.take_append_of_le_length lt.le,List.getElem_append_left lt] at mem
    exact (safe ⟨t,lt,pos,mem⟩).elim
  have : t = L.length := by omega
  subst t
  rwa [List.take_left,List.getElem_concat_length rfl] at mem

theorem retro_bound (safe : ¬retro L) :
    ((satisfying fun a => retro (L ++ [(q,a)])).card : ℝ≥0) ≤ ((charge L q).card : ℝ≥0) := by
  exact Nat.cast_le.mpr (card_le_card fun a ha => retro_last safe ((mem_satisfying _ a).mp ha))

end
end Packed674.Binding

