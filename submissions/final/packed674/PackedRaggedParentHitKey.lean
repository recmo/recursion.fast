import PackedRaggedCanonical
import Batteries.Tactic.OpenPrivate
open private Lvm.Bip.dg_toList_append_mchg from BipartiteMerkle
open private Lvm.Bip.dg_drop_32_append_mchg from BipartiteMerkle

namespace Packed674.Binding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {l : Layer} {i p : Nat} {q : ByteArray} {L : Log} {a root : Digest}

theorem pair_length (l : Layer) (i : Nat) (a b : Digest) :
    (l.pair i a b).size = 69 := by
  simp [Layer.pair,Layer.header,ByteArray.size]

theorem classify_request (pos : 0 < i) (hi : i < 2*l.count) (req : l.NodeRequest i q) :
    classify q = some (decide (q.size = 69), l.idx, i.log2, offset i, bytes l.idx i.log2) := by
  rcases req with ⟨x,y,rfl⟩|⟨row,len,rfl⟩
  · exact classify_key pos hi (.inl (pair_length l i x y)) (index_keys l i hi _).1
  · apply classify_key pos hi _ (index_keys l i hi _).1
    right
    rw [ByteArray.size_append,len,show (l.header i).size = 5 by simp [Layer.header,ByteArray.size]]

theorem pair_child (l : Layer) (p : Nat) (a b : Digest) (bit : Nat) :
    childMchg (l.width (2*p)) (l.pair p a b) bit =
      trimMchg (l.width (2*p)) (if bit = 0 then a else b) := by
  let x := trimMchg (l.width (2*p)) a
  let y := trimMchg (l.width (2*p)) b
  have eq : Lvm.FS.qb (l.pair p a b) = x.toList ++ y.toList ++ (l.header p).data.toList := by
    simp [Lvm.FS.qb,Layer.pair,x,y,ByteArray.data_append]; rfl
  unfold childMchg Lvm.FS.win
  rw [eq]
  by_cases hb : bit = 0
  · rw [ite_eq_left hb,ite_eq_left hb,List.drop_zero,List.append_assoc,Lvm.Bip.dg_toList_append_mchg]
    exact trimMchg_idempotent _ _
  · rw [ite_eq_right hb,ite_eq_right hb,Lvm.Bip.dg_drop_32_append_mchg]
    exact trimMchg_idempotent _ _

end
end Packed674.Binding
