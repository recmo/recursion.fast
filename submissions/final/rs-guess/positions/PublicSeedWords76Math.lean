import ExtractOpening76Suffix

namespace Packed674.Columns14.PublicSeedWords
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open PublicPrefix (tail59 tail_size number_le pack_at mix_limbs)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

def header := ("WHIR-P76-R14").toUTF8 ++
  ByteArray.mk #[83,108,118,109,54,0,0,3,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0]

def headNum := ofLE header.data.toList

def limb (H C W i : Nat) :=
  if i < 5 then H * 2^32 / 2^(64*i) % 2^64
  else if i < 9 then C / 2^(64*(i-5)) % 2^64
  else W % 2^32

theorem join (H C W i : Nat) (hh : H < 2^288) (hc : C < 2^256) (hi : i < 9) :
    (limb H C W i / 2^32 + limb H C W (i+1) * 2^32) % 2^64 =
      (H + 256^36 * C + 256^68 * W) / 2^(64*i) % 2^64 := by
  interval_cases i <;> norm_num [limb] <;> omega

theorem input_digest (c : Digest) (p : Proof) (L : Log) (i : Nat) (hi : i < 4) :
    (crTape c p L).getD i 0 = (packBytes (digestBytes c).data.toList).getD i 0 := by
  have n : (packBytes c.toList).length = 4 := by rw [packBytes_length,Vector.length_toList]
  rw [crTape,getD_toArray,Lvm.X.tape_eq]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simp [n]; omega :
    i < ((packBytes c.toList ++ [toWord p.size]) ++ packBytes p.data.toList).length),
    List.getElem?_append_left (by simp [n]; omega : i < (packBytes c.toList ++ [toWord p.size]).length),
    List.getElem?_append_left (by omega : i < (packBytes c.toList).length)]
  rfl

theorem packed (c : Digest) (p : Proof) (len : 19638 ≤ p.size) (i : Nat) (hi : i < 9) :
    let C := ofLE (digestBytes c).data.toList
    let W := ofLE (tail59 p).data.toList
    (limb headNum C W i / 2^32 + limb headNum C W (i+1) * 2^32) % 2^64 =
      ((packBytes (_root_.Trial.Entry.seed true c (tail59 p) ++ ByteArray.mk #[0]).data.toList).getD i 0).toNat := by
  have hd : (digestBytes c).size = 32 := c.size_toArray
  have hh : header.size = 36 := by decide
  have lt (b : Proof) : ofLE b.data.toList < 256^b.size := by
    simpa using ofLE_lt b.data.toList
  have hiH : headNum < 2^288 := by
    have := lt header
    rw [hh] at this
    exact this
  have hiC : ofLE (digestBytes c).data.toList < 2^256 := by
    have := lt (digestBytes c)
    rw [hd] at this
    exact this
  dsimp only
  rw [join _ _ _ _ hiH hiC hi]
  change _ = ((packBytes (header ++ digestBytes c ++ tail59 p ++ ByteArray.mk #[0]).data.toList).getD i 0).toNat
  rw [pack_at _ _ (by simp only [ByteArray.size_append,hh,hd,tail_size len]; omega)]
  have pad : ofLE (ByteArray.mk #[0]).data.toList = 0 := rfl
  simp only [ByteArray.data_append,Array.toList_append,ofLE_concat,pad,mul_zero,add_zero,
    List.length_append,Array.length_toList,ByteArray.size_data,hh,hd,headNum]

end Packed674.Columns14.PublicSeedWords
