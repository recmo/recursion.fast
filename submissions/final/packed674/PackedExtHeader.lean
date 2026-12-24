import PackedExtStack
import PackedAccepted

-- #674 CompactBCert's header bridge, specialized to the new front.
namespace Packed674.Front
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.CompactB
open Machine
set_option maxRecDepth 7000
set_option maxHeartbeats 480000

theorem header_shift {π raw : Proof} (hπ : 2000 ≤ π.size)
    (heq : π.extract 8 824 = raw.extract 24 840) (hrSz : 840 ≤ raw.data.size)
    {k : Nat} (hk : k < 816) :
    π.data.getD (8 + k) 0 = raw.data.getD (24 + k) 0 := by
  have hget := congrArg (fun b : ByteArray => b.data[k]?) heq
  have hpSz : 2000 ≤ π.data.size := hπ
  have hkP : k < (π.extract 8 824).data.size := by
    rw [ByteArray.data_extract, Array.size_extract]; omega
  have hkR : k < (raw.extract 24 840).data.size := by
    rw [ByteArray.data_extract, Array.size_extract]; omega
  rw [Array.getElem?_eq_getElem hkP, Array.getElem?_eq_getElem hkR] at hget
  have hval := Option.some.inj hget
  simp only [ByteArray.data_extract, Array.getElem_extract] at hval
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : 8 + k < π.data.size),
    Array.getElem?_eq_getElem (by omega : 24 + k < raw.data.size), Option.getD_some]
  exact hval

theorem header_tape {c : Digest} {π raw : Proof} {L : Log} {x : List UInt8}
    (hπ : 2000 ≤ π.size) (hrSz : 840 ≤ raw.data.size)
    (hrawN : raw.extract 16 24 = putLE64 131072)
    (tail : π.extract 8 824 = raw.extract 24 840)
    (hx : x = raw.data.toList.take (V.hdrLen (toVB P17B))) :
    OutputHeader (extractorInput c π L).toArray (hdrView P17B x) := by
  have hhl : V.hdrLen (toVB P17B) = 840 := rfl
  have hN : (hdrView P17B x).n.toNat = 131072 := by
    have hbyteN (k : Nat) (hk : k < 8) : x.getD (16 + k) 0 = (putLE64 131072).data.getD k 0 := by
      have hget := congrArg (fun b : ByteArray => b.data[k]?) hrawN
      have hkR : k < (raw.extract 16 24).data.size := by
        rw [ByteArray.data_extract, Array.size_extract]; omega
      have hkC : k < (putLE64 131072).data.size := by simp [putLE64]; omega
      rw [Array.getElem?_eq_getElem hkR, Array.getElem?_eq_getElem hkC] at hget
      have hval := Option.some.inj hget
      simp only [ByteArray.data_extract, Array.getElem_extract] at hval
      rw [hx, hhl, List.getD_eq_getElem?_getD, List.getElem?_take]
      simp only [show 16 + k < 840 by omega, ↓reduceIte,
          Array.getElem?_toList, Array.getElem?_eq_getElem (by omega : 16 + k < raw.data.size),
          Option.getD_some, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hkC]
      exact hval
    change (rdU64 x 16).toNat = 131072
    rw [toNat_rdU64']
    have hsum : (∑ i ∈ Finset.range 8, (x.getD (16 + i) 0).toNat * 256 ^ i) =
        ∑ i ∈ Finset.range 8, ((putLE64 131072).data.getD i 0).toNat * 256 ^ i :=
      Finset.sum_congr rfl fun i hi => by
        rw [Finset.mem_range] at hi; rw [hbyteN i hi]
    rw [hsum]
    decide
  have hdig (o off : Nat) (ho : 8 * o = 8 + off) (hoff : off + 32 ≤ 816) {i : Nat} (hi : i < 4) :
      (extractorInput c π L).toArray.getD (5 + o + i) 0 =
        (packBytes (rdD x (24 + off)).toList).getD i 0 := by
    have hl : (rdD x (24 + off)).toList.length = 32 := by simp
    have hp : i < (packBytes (rdD x (24 + off)).toList).length := by rw [packBytes_length, hl]; omega
    rw [List.getD_eq_getElem _ _ hp, packBytes_getElem, show 5 + o + i = 5 + (o + i) by omega,
        tape_word (by omega)]
    refine congrArg toWord (Finset.sum_congr rfl fun k hk => ?_)
    rw [Finset.mem_range] at hk
    rw [getD_rdD _ _ (by omega), hx, hhl, getD_take' _ (by omega)]
    have hsh := header_shift hπ tail hrSz (k := off + (8 * i + k)) (by omega)
    rw [show 8 * (o + i) + k = 8 + (off + (8 * i + k)) by omega,
        show 24 + off + (8 * i + k) = 24 + (off + (8 * i + k)) by omega]
    simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList] at hsh ⊢
    rw [hsh]
  suffices h : HdrTapeC (extractorInput c π L).toArray (hdrView P17B x) from ⟨h.1,h.2.2,h.2.1⟩
  refine ⟨hN, fun i hi => ?_, ?_⟩
  · simpa [hdrView, Nat.add_assoc] using hdig 1 0 rfl (by decide) hi
  · have hl : (packBytes (hdrView P17B x).c'.toList).length = 4 := by
      rw [packBytes_length, Vector.length_toList]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
    simpa [hdrView, Nat.add_assoc] using hdig 5 32 rfl (by decide) (by simpa using h1)

end Packed674.Front
