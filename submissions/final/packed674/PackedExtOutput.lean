import PackedFrontPrefix
import PackedExtHeader

namespace Packed674.Front
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
open Lvm6.Whir LeanVM.Protocol.Whir Lvm6.Balanced Machine LeanVM.Protocol.Whir.AffineCombiner
set_option maxRecDepth 7000
set_option maxHeartbeats 460000

theorem output_header {c : Digest} {pi front : Proof} {L : Log}
    (h : expand pi = some front) :
    OutputHeader (crTape c pi L) (hdrView P17B (hdrBytesB front)) := by
  obtain ⟨len,b,eq⟩ := expand_prefix h
  have large : 2000 ≤ pi.size := le_trans (by decide : 2000 ≤ packedSize) len
  let tag := pushU64LE (pushU64LE (ByteArray.mk Cert.magicB.toArray) 1) 131072
  have sz : tag.size = 24 := by decide
  have tail : (pi.extract 8 824).size = 816 := by rw [ByteArray.size_extract]; omega
  change front = tag ++ pi.extract 8 824 ++ b at eq
  have hs : (tag ++ pi.extract 8 824).size = 840 := by rw [ByteArray.size_append,sz,tail]
  refine header_tape large (by rw [ByteArray.size_data,expand_size h]; decide) ?_ ?_ (hdrBytesB_eq front)
  · rw [eq,ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_left_exact _ _ _ _ sz.ge]
    decide
  · rw [eq,ByteArray.extract_append_left_exact _ _ _ _ hs.ge,
      ByteArray.extract_append_right_exact _ _ _ _ sz.le,sz]
    exact (show (pi.extract 8 824).extract 0 816 = _ by
      conv => lhs; arg 3; rw [← tail]
      exact ByteArray.extract_zero_size).symm

theorem output_witness {c : Digest} {pi front : Proof} {L : Log}
    (h : expand pi = some front) (s : Lvm.X.St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (empty : s.o = #[]) (T : Tup LeanVM.Parameters.E2 4)
    (hd : DegLE (Recovery.degree 0) T) (atMem : DecodedAt 0 T s.M) :
    decodeWit (semXIR (crTape c pi L) Machine.finish s).o.toList =
      some (NodeB.witOfB (hdrView P17B (hdrBytesB front)) (stackOf (stackPacked T))) :=
  finish_sem _ s hs hz empty _ (output_header h) _ T hd atMem (children_of_packed T)

end Packed674.Front
