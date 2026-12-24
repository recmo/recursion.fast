import PackedThree

namespace Packed674.Layer
open RecursionFast Lvm.FS Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Packed674.Machine
set_option maxRecDepth 5000
variable {L : Log} {l : Layer} {root : Digest}

theorem Linked.preimage {i : Nat} {d : Digest} (h : l.Linked root L i d) :
    (i = 1 ∧ d = root) ∨ ∃ a b, (l.pair 1 a b,root) ∈ L := by
  induction h with
  | top => exact .inl ⟨rfl,rfl⟩
  | @left i a b d he _ ih | @right i a b d he _ ih =>
    right
    rcases ih with ⟨rfl,rfl⟩|h
    · exact ⟨a,b,he⟩
    · exact h

theorem Checked.preimage {cs poly} (h : Wire.Checked L l root cs poly) :
    ∃ a b, (l.pair 1 a b,root) ∈ L := by
  obtain ⟨_,_,ps,_,_,_,_,_,len,ev⟩ := h.samples
  cases ev with
  | done => cases l <;> cases len
  | @step p _ _ _ _ _ _ _ _ _ op =>
    obtain ⟨hp,_,_,_,link⟩ := op
    have low := (l.leaf_range p hp).1
    have big : 1 < l.count := by cases l <;> decide
    exact link.preimage.resolve_left (by rintro ⟨e,_⟩; omega)

structure RootEntry (l : Layer) (L : Log) (root : Digest) (j : Fin L.length) : Prop where
  query : ∃ a b, L[j.val] = (l.pair 1 a b,root)
  successor : j.val+1 < L.length
  unique : ∀ i : Fin L.length, L[i.val].2 = root → i = j

theorem root_entry {cs poly i} (h : Wire.Checked L l root cs poly)
    (seed : FrozenRoot l L root i) (clean : ¬FullBad L) :
    ∃ j, RootEntry l L root j ∧ j.val < i.val := by
  obtain ⟨a,b,mem⟩ := Checked.preimage h
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (seed.early _ mem)
  rw [List.length_take] at hj
  rw [List.getElem_take] at he
  have nd : (L.map Prod.snd).Nodup := Classical.byContradiction fun e => clean (.inr (.inl e))
  refine ⟨⟨j,by omega⟩,⟨⟨a,b,he⟩,by dsimp; omega,?_⟩,by dsimp; omega⟩
  intro k hk
  have eq : (L.map Prod.snd)[k.val]'(by simp) = (L.map Prod.snd)[j]'(by simp; omega) := by
    simpa only [List.getElem_map,he] using hk
  exact Fin.ext (nd.getElem_inj_iff.mp eq)

variable {j : Fin L.length}

theorem RootEntry.early (e : RootEntry l L root j) (q : ByteArray) (mem : (q,root) ∈ L) :
    (q,root) ∈ L.take (j.val+1) := by
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp mem
  have same := congrArg Fin.val (e.unique ⟨k,hk⟩ (congrArg Prod.snd eq))
  have lt : k < (L.take (j.val+1)).length := by simp; dsimp at same; omega
  exact List.mem_iff_getElem.mpr ⟨k,lt,by rwa [List.getElem_take]⟩

theorem RootEntry.position (e : RootEntry l L root j) (start : Nat) :
    posE4 start L (j.val+1) = posE4 start L j.val + 14 := by
  obtain ⟨a,b,he⟩ := e.query
  have len : (l.pair 1 a b).size = 69 := by
    have size (d : Digest) : (ByteArray.mk d.toArray).size = 32 := d.size_toArray
    simp only [pair,ByteArray.size_append,size,header_size]
  rw [posE4,posE4,entryOff_succ L j.isLt,he,qWords]
  simp only [len]
  omega

end Packed674.Layer
