import PackedRaggedHit
import PackedDrawQuota

namespace Packed674.Binding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {l : Layer} {i p : Nat} {q : ByteArray} {L : Log} {a root : Digest}


def slot (l : Layer) (p : Nat) := if p < l.deep then l.leaf p else 2*l.leaf p

theorem slot_inj (l : Layer) : Function.Injective (slot l) := by
  intro p q eq
  unfold slot Layer.leaf at eq
  split_ifs at eq <;> cases l <;> simp [Layer.deep,Layer.count,Layer.height] at * <;> omega

theorem depth_div {n i s : Nat} (h : n / 2^s = i) (hi : 0 < i) :
    n.log2 = i.log2 + s := by
  have pos : 0 < 2^s := by positivity
  have hn : n ≠ 0 := by intro e; rw [e,Nat.zero_div] at h; omega
  have ⟨le,lt⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt hi)).mp rfl
  apply (Nat.log2_eq_iff hn).mpr
  rw [show i.log2+s+1 = i.log2+1+s by omega,pow_add,pow_add]
  exact ⟨(Nat.le_div_iff_mul_le pos).mp (by rwa [h]),(Nat.div_lt_iff_lt_mul pos).mp (by rwa [h])⟩

theorem slot_div {s : Nat} (hp : p < l.count) (h : l.leaf p / 2^s = i) (hi : 0 < i) :
    slot l p / 2^(height l.idx - i.log2) = i := by
  have dep := depth_div h hi
  rw [leaf_depth l p hp] at dep
  have lev : height l.idx = l.height := by cases l <;> rfl
  unfold slot
  split_ifs at dep ⊢
  · rw [show height l.idx - i.log2 = s by omega]; exact h
  · have large : 1 ≤ l.height := by cases l <;> decide
    rw [show height l.idx - i.log2 = 1+s by omega,pow_add,pow_one,← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2),h]

def expandedHits (l : Layer) (L : Log) : Finset Nat :=
  (range (height l.idx)).biUnion fun k =>
    (ragMchgHitNodes l.idx (k+1) L).biUnion fun j =>
      (range (2^(height l.idx-(k+1)))).image fun r =>
        (2^(k+1)+j)*2^(height l.idx-(k+1)) + r

def exceptions (l : Layer) (L : Log) : Finset Nat :=
  (range l.count).filter fun p => slot l p ∈ expandedHits l L

theorem except_hit {s : Nat} (hp : p < l.count) (h : l.leaf p / 2^s = i)
    (hi : 1 < i) (hit : Hit l L i) : p ∈ exceptions l L := by
  have pos : 0 < i := by omega
  have bound : i < 2*l.count := by
    rw [← h]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (l.leaf_range p hp).2
  have lev := (node_level l i pos bound).1
  have ⟨le,lt⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt pos)).mp rfl
  have nonzero : i.log2 ≠ 0 := by intro e; rw [e] at lt; omega
  refine mem_filter.mpr ⟨mem_range.mpr hp,mem_biUnion.mpr
    ⟨i.log2-1,mem_range.mpr (by omega),?_⟩⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i.log2)]
  let n := 2^(height l.idx-i.log2)
  refine mem_biUnion.mpr ⟨offset i,hit,mem_image.mpr
    ⟨slot l p % n,mem_range.mpr (Nat.mod_lt _ (by unfold n; positivity)),?_⟩⟩
  rw [show 2^i.log2 + offset i = i by unfold offset; omega]
  have eq := Nat.div_add_mod (slot l p) n
  rw [show slot l p / n = i from slot_div hp h pos,mul_comm n] at eq
  exact eq

end
end Packed674.Binding
