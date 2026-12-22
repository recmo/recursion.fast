import PackedExtChainVirtual

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

structure View (π front v : Proof) : Prop where
  hp : 19288 ≤ π.size
  hf : front.size = 7256
  size : v.size = π.size
  header : v.extract 0 840 = front.extract 0 840
  seed : ∀ a b, 6224 ≤ a → a ≤ b → b ≤ 6360 →
    v.extract (a-5384) (b-5384) = π.extract a b
  body : ∀ a b, 840 ≤ a → a ≤ b → b ≤ 7256 →
    v.extract (a+136) (b+136) = front.extract a b
  disk : ∀ a b, 6360 ≤ a → a ≤ b → b ≤ 18256 →
    v.extract (a+1032) (b+1032) = π.extract a b

theorem extract_inside (π : Proof) (a b x y : Nat) (h1 : a ≤ x) (h2 : x ≤ y) (h3 : y ≤ b)
    (_h4 : b ≤ π.size) : (π.extract a b).extract (x-a) (y-a) = π.extract x y := by
  rw [ByteArray.extract_extract,Nat.add_sub_of_le h1,Nat.add_sub_of_le (h1.trans h2),Nat.min_eq_left h3]

theorem virtual_view {π front : Proof} (hp : 19288 ≤ π.size) (hf : front.size = 7256) :
    View π front (virtual π front) := by
  let a := front.extract 0 840
  let b := π.extract 6224 6360
  let c := front.extract 840 7256
  let d := π.extract 6360 18256
  let r := π.extract 19288 π.size
  have ha : a.size = 840 := by unfold a; rw [ByteArray.size_extract]; omega
  have hb : (a ++ b).size = 976 := by unfold b; rw [ByteArray.size_append,ha,ByteArray.size_extract]; omega
  have hc : (a ++ b ++ c).size = 7392 := by unfold c; rw [ByteArray.size_append,hb,ByteArray.size_extract]; omega
  have hd : (a ++ b ++ c ++ d).size = 19288 := virtualPrefix_size (by omega) hf
  have reduce (i j : Nat) (h : j ≤ 19288) :
      (virtual π front).extract i j = (a ++ b ++ c ++ d).extract i j :=
    ByteArray.extract_append_left_exact (a ++ b ++ c ++ d) r _ _ (by omega)
  refine ⟨hp,hf,virtual_size hp hf,?_,?_,?_,?_⟩
  · rw [reduce _ _ (by decide),ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_left_exact _ _ _ _ ha.ge]
    change a.extract 0 840 = a
    rw [← ha,ByteArray.extract_zero_size]
  · intro x y lo xy hi
    rw [reduce _ _ (by omega),ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_right_exact _ _ _ _ (by omega),ha,
      show x-5384-840 = x-6224 by omega,show y-5384-840 = y-6224 by omega]
    exact extract_inside π _ _ _ _ lo xy hi (by omega)
  · intro x y lo xy hi
    rw [reduce _ _ (by omega),ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_right_exact _ _ _ _ (by omega),hb,
      show x+136-976 = x-840 by omega,show y+136-976 = y-840 by omega]
    exact extract_inside front _ _ _ _ lo xy hi (by omega)
  · intro x y lo xy hi
    rw [reduce _ _ (by omega),ByteArray.extract_append_right_exact _ _ _ _ (by omega),hc,
      show x+1032-7392 = x-6360 by omega,show y+1032-7392 = y-6360 by omega]
    exact extract_inside π _ _ _ _ lo xy hi (by omega)

end Packed674.Machine.Chain
