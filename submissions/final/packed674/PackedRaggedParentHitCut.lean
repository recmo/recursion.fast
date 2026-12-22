import PackedRaggedCanonical

namespace Packed674.Binding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {l : Layer} {i p s cutoff : Nat} {q : ByteArray} {L R : Log} {a root : Digest}

theorem unique_cut (le : cutoff ≤ R.length) (sub : List.IsPrefix R L) (clean : ¬Lvm.FS.FullBad L)
    (hp : p < l.count) (miss : p ∉ exceptions l R) (root : Digest) :
    l.Unambiguous (L.take cutoff) root p := by
  obtain ⟨suffix,rfl⟩ := sub
  rw [List.take_append_of_le_length le]
  have ok := Lvm.FS.not_fullBad_of_append (Lvm.FS.not_fullBad_of_append
    (show ¬Lvm.FS.FullBad ((R.take cutoff ++ R.drop cutoff) ++ suffix) by
      rwa [List.take_append_drop]))
  apply unique_path ok hp _ root
  intro bad
  obtain ⟨h,hh⟩ := mem_filter.mp bad
  refine miss (mem_filter.mpr ⟨h,?_⟩)
  obtain ⟨n,hn,hn'⟩ := mem_biUnion.mp hh
  obtain ⟨j,hj,hpos⟩ := mem_biUnion.mp hn'
  refine mem_biUnion.mpr ⟨n,hn,mem_biUnion.mpr ⟨j,?_,hpos⟩⟩
  have more := ragMchgHitNodes_subset_append l.idx (n+1) (suffix := R.drop cutoff) hj
  rwa [List.take_append_drop] at more

theorem narrow_hit (top : ¬ragBadTop28 L) (hi : 1 < i) (hit : Hit l L i) : l.width i < 31 := by
  have dep : 1 ≤ i.log2 := by
    have hu := ((Nat.log2_eq_iff (by omega : i ≠ 0)).mp rfl).2
    by_contra! h
    rw [show i.log2 = 0 by omega] at hu
    omega
  by_contra! wide
  have bound : bytes l.idx i.log2 ≤ 31 := by unfold bytes; split_ifs <;> omega
  have eq : bytes l.idx i.log2 = mchgTopBytes :=
    Nat.le_antisymm bound (by rw [node_width]; exact wide)
  obtain ⟨_,t,ht,hm⟩ := mem_filter.mp hit
  rw [List.getElem?_eq_getElem ht] at hm
  obtain ⟨isInt,key,seen⟩ := hm
  exact top ⟨t,ht,l.idx,i.log2,dep,eq,isInt,offset i,key,seen⟩

end
end Packed674.Binding
