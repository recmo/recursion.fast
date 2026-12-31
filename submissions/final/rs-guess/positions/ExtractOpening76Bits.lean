import ExtractOpening76Body

namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000


theorem take_mod (xs : List UInt8) (n : Nat) :
    ofLE (xs.take n) = ofLE xs % 256^n := by
  by_cases h : n ≤ xs.length
  · exact (ofLE_take_mod _ _ h).symm
  · rw [List.take_of_length_le (by omega),Nat.mod_eq_of_lt
      ((ofLE_lt xs).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem eight (p : Proof) (j : Nat) (h : 8*j ≤ p.size) :
    ofLE (eightBytes p (8*j)) = ofLE p.data.toList / 2^(64*j) % 2^64 := by
  rw [eightBytes,take_mod,← ofLE_drop_div _ _ (by simpa using h)]
  rw [show 256^(8*j) = (2:Nat)^(64*j) by
    rw [show 256 = (2:Nat)^8 by decide,← pow_mul,← Nat.mul_assoc]]
  rfl

theorem physical (c : Digest) (p : Proof) (L : Log) (j : Nat) (hj : 8*j < p.size) :
    ((extractorInput c p L).toArray.getD (5+j) 0).toNat =
      ofLE p.data.toList / 2^(64*j) % 2^64 := by
  rw [physical_word_bits c p L j (by omega),eight _ _ hj.le,toNat_toWord (Nat.mod_lt _ (by decide))]

theorem mix_limbs (v b s w : Nat) (hs : s < 64) (hw : w ≤ 64)
    (hi : 64 < s+w → b = v / 2^64 % 2^64) :
    (v % 2^64 / 2^s + b * 2^(64-s)) % 2^w = v / 2^s % 2^w := by
  have split : v / 2^s = v % 2^64 / 2^s + 2^(64-s) * (v / 2^64) := by
    conv_lhs => rw [← Nat.mod_add_div v (2^64),
      show (2:Nat)^64 = 2^s * 2^(64-s) by rw [← pow_add]; congr 1; omega]
    rw [mul_assoc,Nat.add_mul_div_left _ _ (by positivity)]
    rw [← pow_add,show s+(64-s)=64 by omega]
  rw [split,mul_comm b,Nat.add_mod,Nat.add_mod (v % 2^64 / 2^s) (2^(64-s)*(v / 2^64))]
  by_cases lo : s+w ≤ 64
  · have d : 2^w ∣ (2:Nat)^(64-s) := pow_dvd_pow _ (by omega)
    rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left d _),Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left d _)]
  · have d : 2^w ∣ (2:Nat)^64 := pow_dvd_pow _ hw
    rw [hi (by omega),Nat.mul_mod, Nat.mod_mod_of_dvd _ d,← Nat.mul_mod]

theorem restore_exact (c : Digest) (p : Proof) (L : Log) (i w : Nat)
    (pos : 0 < w) (hw : w ≤ 64) (fit : i+w ≤ 8*p.size) :
    restoredValue (extractorInput c p L).toArray i w =
      toWord (ofLE p.data.toList / 2^i % 2^w) := by
  let I := (extractorInput c p L).toArray
  let j := i/64
  let s := i%64
  let b := I.getD (5+j+1) 0
  let a := I.getD (5+j) 0
  let v := ofLE p.data.toList / 2^(64*j)
  have offset : 64*j+s = i := by unfold j s; omega
  have hs : s < 64 := Nat.mod_lt _ (by decide)
  have low : a.toNat = v % 2^64 := physical c p L j (by omega)
  have high (h : 64 < s+w) : b.toNat = v / 2^64 % 2^64 := by
    rw [show b = I.getD (5+(j+1)) 0 from rfl]
    unfold I v
    rw [physical c p L (j+1) (by omega),Nat.div_div_eq_div_mul,← pow_add,Nat.mul_succ]
  have join : (if s = 0 then a else (a >>> s) + (b <<< (64-s))).toNat =
      (v % 2^64 / 2^s + b.toNat * 2^(64-s)) % 2^64 := by
    split
    next hz => simp [hz,low,Nat.add_mul_mod_self_right]
    next =>
      rw [BitVec.toNat_add,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,low,
        Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.add_mod_mod]
  have d : 2^w ∣ (2:Nat)^64 := pow_dvd_pow _ hw
  have lim : 2^w ≤ (2:Nat)^64 := Nat.pow_le_pow_right (by decide) hw
  apply BitVec.eq_of_toNat_eq
  rw [restoredValue,ite_eq_right (by omega),ite_eq_right (by omega)]
  change ((if s = 0 then a else (a >>> s) + (b <<< (64-s))) &&& toWord (2^w-1)).toNat = _
  rw [BitVec.toNat_and,join,toNat_toWord (show 2^w-1 < 2^64 by omega),
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ d,mix_limbs _ _ _ _ hs hw high,
    toNat_toWord ((Nat.mod_lt _ (show 0 < 2^w by positivity)).trans_le lim)]
  unfold v
  rw [Nat.div_div_eq_div_mul,← pow_add,offset]

end Packed674.Columns14.PublicPrefix
