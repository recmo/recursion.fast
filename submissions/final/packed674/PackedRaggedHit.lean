import PackedRaggedKey

namespace Packed674.Binding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {l : Layer} {i p : Nat} {q : ByteArray} {L : Log} {a root : Digest}


def Hit (l : Layer) (L : Log) (i : Nat) :=
  offset i ∈ ragMchgHitNodes l.idx i.log2 L

theorem hit_of_earlier {q' : ByteArray} {b : Digest} {t s : Nat}
    (pos : 0 < i) (hi : i < 2*l.count) (earlier : s < t)
    (first : L[s]? = some (q',b)) (last : L[t]? = some (q,a))
    (len : q.size = 69 ∨ q.size = 261)
    (key : mchgHdr5OfQuery q = hdr5Word (l.nodeTag i) (l.idx * 2^29+i))
    (size : q'.size = q.size) (hdr : mchgHdr5OfQuery q' = mchgHdr5OfQuery q)
    (ans : trimMchg (l.width i) b = trimMchg (l.width i) a) : Hit l L i := by
  have ht := List.getElem?_eq_some_iff.mp last
  refine mem_filter.mpr ⟨mem_range.mpr (node_level l i pos hi).2,t,ht.choose,?_⟩
  rw [last]
  refine ⟨_,classify_key pos hi len key,mem_union_left _ ?_⟩
  have mem : (q',b) ∈ L.take t := List.mem_iff_getElem?.mpr
    ⟨s,by rwa [List.getElem?_take_of_lt earlier]⟩
  apply List.mem_toFinset.mpr
  refine List.mem_map.mpr ⟨(q',b),List.mem_filter.mpr ⟨mem,?_⟩,?_⟩
  · have c := classify_key pos hi (q := q') (size ▸ len) (hdr.trans key)
    simp [c]
  · rw [node_width]; exact ans

theorem hit_of_competing (pos : 0 < i) (hi : i < 2*l.count)
    (len : q.size = (if i < l.count then 64 else 256))
    (mem : (q ++ l.header i,a) ∈ L) (clash : l.Competing i L (q ++ l.header i) a) :
    Hit l L i := by
  obtain ⟨z,b,other,ne,size,hdr,ans⟩ := clash
  have sz : (q ++ l.header i).size = 69 ∨ (q ++ l.header i).size = 261 := by
    rw [ByteArray.size_append,len,show (l.header i).size = 5 by simp [Layer.header,ByteArray.size]]
    split <;> decide
  have key := (index_keys l i hi q).1
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp other
  rcases lt_trichotomy k j with lt|eq|gt
  · exact hit_of_earlier pos hi lt hk hj sz key size hdr ans
  · subst k
    exact (ne (Prod.mk.inj (Option.some.inj (hk.symm.trans hj))).1).elim
  · exact hit_of_earlier pos hi gt hj hk (by rw [size]; exact sz)
      (hdr.trans key) size.symm hdr.symm ans.symm

end
end Packed674.Binding
