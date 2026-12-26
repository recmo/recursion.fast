import CompactL0
import PackedBundle0301

namespace CompactL0
open Packed674 Packed674.Layer RecursionFast Lvm.Bip

-- The native tag and high index byte follow from the actual heap bounds.
theorem header_first (p : Nat) (hp : p < Layer.first.count) :
    Layer.first.header (Layer.first.leaf p) =
      ⟨(hdr5Bytes 0xe3 (Layer.first.leaf p)).toArray⟩ := by
  obtain ⟨lo,hi⟩ := Layer.first.leaf_range p hp
  have lg : (Layer.first.leaf p).log2 = 23 :=
    (Nat.log2_eq_iff (by change 8388608 ≤ _ at lo; omega)).mpr ⟨lo,hi⟩
  unfold header width
  rw [ite_eq_left lo]
  simp [lg, height, idx]

theorem leaf_query {n : Nat} (hn : n < 256) (x : ByteArray) (hx : x.size = n)
    (p : Nat) (hp : p < Layer.first.count) :
    swap n (x ++ zeros n ++ Layer.first.header (Layer.first.leaf p)) =
      x ++ Layer.first.header (Layer.first.leaf p) := by
  rw [header_first p hp]
  let i := Layer.first.leaf p
  let h : ByteArray := ⟨(hdr5Bytes 0xe3 i).toArray⟩
  have hh : h.size = 5 := rfl
  have top : i / 16777216 = 0 := Nat.div_eq_of_lt (Layer.first.leaf_range p hp).2
  apply compact_query hn hx hh
  have sz : (x ++ h).size = n + 5 := by rw [ByteArray.size_append,hx,hh]
  refine ⟨sz, ?_, ?_⟩
  · rw [getElem?_pos _ _ (by omega), ByteArray.getElem_append_right (by omega)]
    subst n
    simp [h, hdr5Bytes, u32LE, ByteArray.getElem_eq_getElem_data]
  · rw [getElem?_pos _ _ (by omega), ByteArray.getElem_append_right (by omega)]
    subst n
    simp [h, hdr5Bytes, u32LE, top, ByteArray.getElem_eq_getElem_data]

theorem recover_leaf {n : Nat} (hn : n < 256) (x : ByteArray) (hx : x.size = n)
    (p : Nat) (hp : p < Layer.first.count) :
    (swap n (x ++ Layer.first.header (Layer.first.leaf p))).extract 0 256 = x ++ zeros n := by
  have inv := involution hn (x ++ zeros n ++ Layer.first.header (Layer.first.leaf p))
  rw [leaf_query hn x hx p hp] at inv
  rw [inv, ByteArray.extract_append_eq_left (full_size hn hx).symm]

theorem pair_unchanged {n : Nat} (hn : n = 176 ∨ n = 192)
    (l : Layer) (id : Nat) (a b : Digest) :
    swap n (l.pair id a b) = l.pair id a b := by
  have sz : (l.pair id a b).size = 69 := by
    simp [pair, header, ByteArray.size, hdr5Bytes, u32LE]
  exact unchanged (by omega) _ (by omega) (by omega)

def check (n : Nat) (root : Digest) (rows : List (Nat × ByteArray))
    (buf : ByteArray) (k : Nat) : OProg (Option Nat) :=
  program n (Layer.first.check root rows buf k)

theorem check_replay (n : Nat) (hn : n < 256) (root : Digest)
    (rows : List (Nat × ByteArray)) (buf : ByteArray) (k : Nat) (tr : Trace) :
    (check n root rows buf k).runSeq (trace n tr) =
      (Layer.first.check root rows buf k).runSeq tr := replay hn _ _

end CompactL0
