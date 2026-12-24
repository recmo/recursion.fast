import PackedBinding

namespace Packed674.Layer
open Lvm6.CompactB RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
set_option maxRecDepth 5000
set_option maxHeartbeats 450000
variable {l : Layer} {pre : Log} {root : Digest} {p i : Nat}

theorem Unambiguous.walk (h : l.Unambiguous pre root p)
    {a : Digest} (link : l.Linked root pre i a)
    (shift : Nat) (hid : l.leaf p / 2^shift = i) (hi : i < 2*l.count) :
    l.prefixWalk pre p root shift i.log2 = some (trimMchg (l.width i) a) := by
  induction link generalizing shift with
  | top => rw [show (1:Nat).log2 = 0 by decide,prefixWalk,show l.width 1 = 32 from rfl,trimMchg_32]
  | @left i a b d he par ih =>
    have pos := par.positive
    have dep : (2*i).log2 = i.log2+1 := child_log i 0 pos (by decide)
    have eq := parent_index (p := l.leaf p) (shift := shift) (i := i) (bit := 0) (by decide) hid
    have prev := ih (shift+1) eq (by omega)
    let x := trimMchg (l.width (2*i)) a
    let y := trimMchg (l.width (2*i)) b
    let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray
    have len : q.size = (if i < l.count then 64 else 256) := by
      rw [ite_eq_left (by omega)]
      unfold q
      rw [ByteArray.size_append]
      change x.toArray.size + y.toArray.size = 64
      rw [x.size_toArray,y.size_toArray]
    obtain ⟨z,key⟩ := h.key _ eq pos (by omega) q d par he len
    have half := halves x y (l.header i) (l.leaf p / 2^shift % 2)
    have branch : l.leaf p / 2^shift % 2 = 0 := by omega
    simp only [ite_eq_left branch] at half
    rw [dep,prefixWalk,prev]
    simp only [bind,Option.bind_some,eq,key,pure,ite_eq_left branch]
    exact congrArg some (packBytes_digest_inj half)
  | @right i a b d he par ih =>
    have pos := par.positive
    have dep : (2*i+1).log2 = i.log2+1 := child_log i 1 pos (by decide)
    have eq := parent_index (p := l.leaf p) (shift := shift) (i := i) (bit := 1) (by decide) hid
    have prev := ih (shift+1) eq (by omega)
    let x := trimMchg (l.width (2*i)) a
    let y := trimMchg (l.width (2*i)) b
    let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray
    have len : q.size = (if i < l.count then 64 else 256) := by
      rw [ite_eq_left (by omega)]
      unfold q
      rw [ByteArray.size_append]
      change x.toArray.size + y.toArray.size = 64
      rw [x.size_toArray,y.size_toArray]
    obtain ⟨z,key⟩ := h.key _ eq pos (by omega) q d par he len
    have half := halves x y (l.header i) (l.leaf p / 2^shift % 2)
    have branch : ¬ l.leaf p / 2^shift % 2 = 0 := by omega
    simp only [ite_eq_right branch] at half
    rw [dep,prefixWalk,prev,sibling_width l pos]
    simp only [bind,Option.bind_some,eq,key,pure,ite_eq_right branch]
    exact congrArg some (packBytes_digest_inj half)

theorem Unambiguous.row (h : l.Unambiguous pre root p) {row : ByteArray}
    (op : l.Opened root pre p row) : l.prefixRow pre root p = some row := by
  obtain ⟨hp,sz,d,mem,link⟩ := op
  obtain ⟨lo,hi⟩ := l.leaf_range p hp
  obtain ⟨z,key⟩ := h.key 0 (by simp) link.positive hi row d link mem (by rwa [ite_eq_right (not_lt.mpr lo)])
  rw [prefixRow,h.walk link 0 (by simp) hi]
  simp only [bind,Option.bind_some,key,pure]
  rw [ByteArray.extract_append_left_exact _ _ _ _ sz.ge,← sz,ByteArray.extract_zero_size]

end Packed674.Layer
