import PackedRaggedPool
import PackedBindingRow
import PackedFreeze

namespace Packed674.Binding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {l : Layer} {i p : Nat} {q : ByteArray} {L : Log} {a root : Digest}

def offset (i : Nat) := i - 2^i.log2

theorem node_width (l : Layer) (i : Nat) : bytes l.idx i.log2 = l.width i := by
  cases l <;> simp [bytes,height,Layer.idx,Layer.width,Layer.height] <;> grind

theorem node_level (l : Layer) (i : Nat) (pos : 0 < i) (hi : i < 2*l.count) :
    i.log2 ≤ height l.idx ∧ offset i < 2^i.log2 := by
  have ⟨le,lt⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt pos)).mp rfl
  have bound : i < 2^(height l.idx+1) := by
    cases l <;> simp [Layer.count,height,Layer.idx] at * <;> omega
  rw [pow_succ] at lt
  unfold offset
  exact ⟨Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun h => (Nat.not_le_of_lt bound)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans le))),by omega⟩

theorem ofU32_bound (a b c d : UInt8) : ofU32LE a b c d < 2^32 := by
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  have := d.toNat_lt
  unfold ofU32LE
  omega

theorem parts_bound {tag : UInt8} {n : Nat} (h : mchgHdr5Parts q = some (tag,n)) : n < 2^32 := by
  unfold mchgHdr5Parts at h
  split at h
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    apply ofU32_bound
  · cases h

theorem classify_key (pos : 0 < i) (hi : i < 2*l.count)
    (len : q.size = 69 ∨ q.size = 261)
    (key : mchgHdr5OfQuery q = hdr5Word (l.nodeTag i) (l.idx * 2^29+i)) :
    classify q = some (decide (q.size = 69), l.idx, i.log2, offset i, bytes l.idx i.log2) := by
  have sz : 5 ≤ q.size := by omega
  obtain ⟨tag,n,h⟩ : ∃ t n, mchgHdr5Parts q = some (t,n) := by
    rw [mchgHdr5Parts,dite_eq_left sz]
    exact ⟨_,_,rfl⟩
  rw [mchgHdr5OfQuery,h] at key
  have hn := parts_bound h
  have bn := node_range l i hi
  have eq := congrArg BitVec.toNat key
  simp only [hdr5Word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt bn] at eq
  have htag := tag.toNat_lt
  have htag2 := (l.nodeTag i).toNat_lt
  have same : n = l.idx * 2^29 + i := by omega
  have bi : i < 2^29 := by cases l <;> simp [Layer.count] at hi <;> omega
  have dt : n / 2^29 = l.idx := by omega
  have di : n % 2^29 = i := by omega
  have ht : l.idx < 3 := by cases l <;> decide
  obtain ⟨lev,off⟩ := node_level l i pos hi
  unfold offset at *
  simp only [classify,guard,ite_eq_left len,h,bind,Option.bind_some,pure,dt,di,ite_eq_left (show l.idx < 3 ∧ 1 ≤ i ∧ i.log2 ≤ height l.idx ∧ i - 2^i.log2 < 2^i.log2 from ⟨ht,pos,lev,off⟩)]

end
end Packed674.Binding
