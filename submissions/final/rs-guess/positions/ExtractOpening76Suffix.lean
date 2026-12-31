import ExtractOpening76Bits
import Recover76

namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

open _root_.Trial.Entry
set_option exponentiation.threshold 2048

def tail59 (p : Proof) := p.extract (p.size-59) p.size

theorem tail_size {p : Proof} (h : 19638 ≤ p.size) : (tail59 p).size = 59 := by
  rw [tail59,ByteArray.size_extract]; omega

theorem number_le (w : Proof) : _root_.Trial.number w = ofLE w.data.toList := by
  simp [_root_.Trial.number,ofLE]

theorem tail_number {p : Proof} (h : 19638 ≤ p.size) :
    _root_.Trial.number (tail59 p) = ofLE p.data.toList / 2^(8*(p.size-59)) := by
  rw [number_le,tail59,ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,
    List.take_of_length_le (by rw [List.length_drop,Array.length_toList,ByteArray.size_data])]
  rw [← ofLE_drop_div _ _ (by rw [Array.length_toList,ByteArray.size_data]; omega),pow_mul]
  rfl

theorem bytes_size (n x : Nat) : (_root_.Trial.bytes n x).size = n := by
  simp [_root_.Trial.bytes,ByteArray.size]

theorem bytes_cons (n x : Nat) : (_root_.Trial.bytes (n+1) x).data.toList =
    x.toUInt8 :: (_root_.Trial.bytes n (x / 256)).data.toList := by
  apply List.ext_getElem
  · simp [_root_.Trial.bytes]
  intro j hj hk
  cases j with
  | zero => simp [_root_.Trial.bytes]
  | succ j =>
    rw [List.getElem_cons_succ]
    simp only [Array.getElem_toList,_root_.Trial.bytes,Array.getElem_map,Array.getElem_range,
      Nat.shiftRight_eq_div_pow,Nat.mul_succ,pow_add,mul_comm (2^(8*j)),Nat.div_div_eq_div_mul]
    rfl

theorem bytes_le (n x : Nat) : ofLE (_root_.Trial.bytes n x).data.toList = x % 256^n := by
  induction n generalizing x with
  | zero => simp [_root_.Trial.bytes,ofLE,Nat.mod_one]
  | succ n ih =>
    rw [bytes_cons,ofLE_cons,ih,pow_succ',Nat.mod_mul]
    rfl

theorem pack_at (p : Proof) (j : Nat) (h : 8*j+8 ≤ p.size) :
    ((packBytes p.data.toList).getD j 0).toNat = ofLE p.data.toList / 2^(64*j) % 2^64 := by
  rw [alignedWord _ h]
  have e : (p.extract (8*j) (8*j+8)).data.toList = eightBytes p (8*j) := by
    rw [eightBytes,ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,Nat.add_sub_cancel_left]
  rw [e,eight _ _ (by omega),toNat_toWord (Nat.mod_lt _ (by decide))]

theorem bytes_at (x j : Nat) (h : j < 4) :
    ((packBytes (_root_.Trial.bytes 32 x).data.toList).getD j 0).toNat =
      x / 2^(64*j) % 2^64 := by
  rw [pack_at _ _ (by rw [bytes_size]; omega),bytes_le]
  interval_cases j <;> norm_num <;> omega

def startWord (i : Nat) := (if i < 4 then 0 else 236) + (if i%4 = 3 then 172 else 64*(i%4))
def startBits (i : Nat) := if i%4 = 2 then 44 else 64

theorem unpack_limb (v j : Nat) (h : j < 4) (second : Bool) :
    let i := if second then 4+j else j
    let x := if second then (_root_.Trial.unpack 20 20 v).2 else (_root_.Trial.unpack 20 20 v).1
    ((packBytes (_root_.Trial.bytes 32 x).data.toList).getD j 0).toNat =
      v / 2^(startWord i) % 2^(startBits i) := by
  dsimp only
  rw [bytes_at _ _ h]
  cases second <;> interval_cases j <;> norm_num [_root_.Trial.unpack,startWord,startBits] <;> omega

theorem suffix_extract (c : Digest) (p : Proof) (L : Log) (hp : 19638 ≤ p.size)
    (i w : Nat) (pos : 0 < w) (hw : w ≤ 64) (fit : i+w ≤ 472) :
    restoredValue (extractorInput c p L).toArray (8*(p.size-59)+i) w =
      toWord (_root_.Trial.number (tail59 p) / 2^i % 2^w) := by
  rw [restore_exact c p L _ _ pos hw (by omega),tail_number hp,Nat.div_div_eq_div_mul,← pow_add]

end Packed674.Columns14.PublicPrefix
