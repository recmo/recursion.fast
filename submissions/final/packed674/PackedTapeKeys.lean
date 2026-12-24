import PackedIndexKeys
import BipartiteIndex

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS

theorem tape_answer {pL : Nat} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) {k : Nat} (hk : k < L.length)
    (l : Layer) (i : Nat)
    (hHdr : mchgHdrKey (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      hdr5Word (l.nodeTag i) (l.idx * 2^29 + i)) :
    ansWMchg (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      lanes (trimMchg (l.width i) L[k].2) := by
  have hw : l.width i = 29 ∨ l.width i = 30 ∨ l.width i = 31 ∨ l.width i = 32 := by
    unfold width; dsimp only; split_ifs <;> simp
  have hbwV : mchgWidthValid (l.width i) := by
    unfold mchgWidthValid; rw [ite_eq_right (by decide)]; omega
  have hbwR : 23 ≤ l.width i ∧ l.width i ≤ 32 := by omega
  have htagLow : (l.nodeTag i).toNat % 16 = mchgWidthCode (l.width i) := by
    unfold nodeTag; split <;> rcases hw with h | h | h | h <;> rw [h] <;> decide
  have hmod16 : (hdr5Word (l.nodeTag i) (l.idx * 2^29 + i)).toNat % 16 =
      mchgWidthCode (l.width i) := by
    unfold hdr5Word
    have hlt : (l.nodeTag i).toNat + 256 * ((l.idx * 2^29+i) % 2^32) < 2^64 := by
      have := UInt8.toNat_lt (l.nodeTag i); omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  unfold ansWMchg
  rw [hHdr, ansW_entry4 c π L hs hq ht hk, ← lanesLabelMchg_digest hbwR.1 hbwR.2]
  unfold lanesLabelMchg mchgMask2Word mchgMaskWord
  rw [hmod16, wordLabelMchg2_eq_mask hbwV, wordLabelMchg_eq_mask hbwV]
  rfl

-- The old metadata parser fixes the leaf depth. Establish the key
-- directly from the packed suffix at either depth instead.
theorem tape_keys {pL : Nat} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) {k : Nat} (hk : k < L.length)
    (l : Layer) (i : Nat) (hi : i < 2*l.count) (q : ByteArray)
    (he : L[k].1 = q ++ l.header i) (hlen : q.size = if i < l.count then 64 else 256) :
    sortTagW ((extractorInput c π L).toArray.getD (toWord (posE4 pL L k)).toNat 0) =
      toWord (if i < l.count then 0 else 2) ∧
    mchgHdrKey (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      hdr5Word (l.nodeTag i) (l.idx * 2^29 + i) ∧
    ansWMchg (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      lanes (trimMchg (l.width i) L[k].2) := by
  have sz : (l.header i).size = 5 := by simp [header,ByteArray.size]
  have hsz : L[k].1.size = (if i < l.count then 64 else 256) + 5 := by
    rw [he,ByteArray.size_append,hlen,sz]
  have hlen' : L[k].1.size = 69 ∨ L[k].1.size = 349 ∨ L[k].1.size = 261 := by
    rw [hsz]; split <;> decide
  have hHdr := mchgHdrKey_entry4 c π L hs hq ht hk
  rw [ite_eq_left hlen',he,(index_keys l i hi q).1] at hHdr
  refine ⟨?_,hHdr,?_⟩
  · rw [tagW_entry4 c π L hs hq ht hk,hsz]; split <;> rfl
  exact tape_answer c π L hs hq ht hk l i hHdr
end Packed674.Layer
