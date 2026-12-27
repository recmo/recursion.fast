import PrivateStage

-- Live spans of the single-digest replay, adapted from SharedHistory.
section ScopePackedExtChainView

namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

structure View (π front v : Proof) : Prop where
  hp : 15592 ≤ π.size
  hf : front.size = 4552
  header : v.extract 0 56 = (front.extract 0 120).extract 0 56
  seed : ∀ a b, 3864 ≤ a → a ≤ b → b ≤ 4000 →
    v.extract (a-3744) (b-3744) = π.extract a b
  body : ∀ a b, 120 ≤ a → a ≤ b → b ≤ 4552 →
    v.extract (a+136) (b+136) = front.extract a b
  disk : ∀ a b, 4000 ≤ a → a ≤ b → b ≤ 14904 →
    v.extract (a+688) (b+688) = π.extract a b

theorem extract_inside (π : Proof) (a b x y : Nat) (h1 : a ≤ x) (h2 : x ≤ y) (h3 : y ≤ b)
    (_h4 : b ≤ π.size) : (π.extract a b).extract (x-a) (y-a) = π.extract x y := by
  rw [ByteArray.extract_extract,Nat.add_sub_of_le h1,Nat.add_sub_of_le (h1.trans h2),Nat.min_eq_left h3]

theorem virtualPrefix_size {π front : Proof} (hp : 14904 ≤ π.size) (hf : front.size = 4552) :
    (PrivateEntry.logicalPrefix π front).size = 15592 := by
  simp only [PrivateEntry.logicalPrefix,ByteArray.size_append,ByteArray.size_extract]
  change _ + 64 + _ + _ + _ = _
  omega

theorem virtual_view {π front : Proof} (hp : 15592 ≤ π.size) (hf : front.size = 4552) :
    View π front (PrivateEntry.logicalPrefix π front) := by
  let a := front.extract 0 56 ++ ByteArray.mk (Array.replicate 64 0)
  let b := π.extract 3864 4000
  let c := front.extract 120 4552
  let d := π.extract 4000 14904
  have ha : a.size = 120 := by
    unfold a; rw [ByteArray.size_append,ByteArray.size_extract]; change _ + 64 = _; omega
  have hb : (a ++ b).size = 256 := by unfold b; rw [ByteArray.size_append,ha,ByteArray.size_extract]; omega
  have hc : (a ++ b ++ c).size = 4688 := by unfold c; rw [ByteArray.size_append,hb,ByteArray.size_extract]; omega
  change View π front (a ++ b ++ c ++ d)
  refine ⟨hp,hf,?_,?_,?_,?_⟩
  · rw [ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_left_exact _ _ _ _ (by omega)]
    have n : (front.extract 0 56).size = 56 := by rw [ByteArray.size_extract]; omega
    unfold a
    rw [ByteArray.extract_append_left_exact _ _ _ _ n.ge,ByteArray.extract_extract,ByteArray.extract_extract]
    rfl
  · intro x y lo xy hi
    rw [ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_right_exact _ _ _ _ (by omega),ha,
      show x-3744-120 = x-3864 by omega,show y-3744-120 = y-3864 by omega]
    exact extract_inside π _ _ _ _ lo xy hi (by omega)
  · intro x y lo xy hi
    rw [ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_right_exact _ _ _ _ (by omega),hb,
      show x+136-256 = x-120 by omega,show y+136-256 = y-120 by omega]
    exact extract_inside front _ _ _ _ lo xy hi (by omega)
  · intro x y lo xy hi
    rw [ByteArray.extract_append_right_exact _ _ _ _ (by omega),hc,
      show x+688-4688 = x-4000 by omega,show y+688-4688 = y-4000 by omega]
    exact extract_inside π _ _ _ _ lo xy hi (by omega)

end Packed674.Columns14.SharedChain

end ScopePackedExtChainView
