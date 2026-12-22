import PackedFoldRow

namespace Packed674.BEEP
open Lvm
set_option maxHeartbeats 130000

theorem bytes_fold (f : Nat → UInt8) (n k acc : Nat) :
    (List.range' k n).foldl (fun x j => x+(f j).toNat * 256^j) acc =
      acc + CompPoly.Bytes.ofListLE ((List.range' k n).map f) * 256^k := by
  induction n generalizing k acc with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ,List.foldl_cons,ih,List.map_cons,CompPoly.Bytes.ofListLE_cons,pow_succ]
    ring

theorem little_fold (a : ByteArray) (i n : Nat) :
    Layer.little a i n = (List.range n).foldl (fun x j => x+a[i+j]!.toNat*256^j) 0 := by
  simp only [Layer.little,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,Std.Legacy.Range.size,Nat.sub_zero,
    Nat.add_sub_cancel,Nat.div_one,List.range_eq_range']
  rfl

theorem little_vec_nat (a : ByteArray) (i : Nat) (v : Vector UInt8 8)
    (h : ∀ j : Nat, (hj : j < 8) → a[i+j]! = v[j]) :
    Layer.little a i 8 = CompPoly.Bytes.ofVecLE v := by
  let f := fun j => a[i+j]!
  have vl : (List.range' 0 8).map f = v.toList := by
    apply List.ext_getElem (by simp)
    intro k hk hk'
    have lt : k < 8 := by simpa using hk
    simpa [f,List.getElem_range'] using h k lt
  rw [little_fold,List.range_eq_range',CompPoly.Bytes.ofVecLE,← vl]
  simpa only [zero_add,pow_zero,mul_one] using bytes_fold f 8 0 0

theorem little_vec (a : ByteArray) (i : Nat) (v : Vector UInt8 8)
    (h : ∀ j : Nat, (hj : j < 8) → a[i+j]! = v[j]) :
    (⟨(Layer.little a i 8).toUInt64⟩ : FK) = FK.ofBytes v := by
  rw [little_vec_nat a i v h,← FK.ofBytes_toNat]
  simp

theorem little_append (a b : ByteArray) (i : Nat) (h : i+8 ≤ a.size) :
    Layer.little (a++b) i 8 = Layer.little a i 8 := by
  let v : Vector UInt8 8 := Vector.ofFn fun j => a[i+j.val]!
  have hv (j : Nat) (hj : j < 8) : a[i+j]! = v[j] := by simp [v]
  rw [little_vec_nat a i v hv]
  refine little_vec_nat _ _ v ?_
  intro j hj
  rw [← hv j hj,getElem!_pos _ _ (by rw [ByteArray.size_append]; omega),
    ByteArray.getElem_append_left (by omega),getElem!_pos a _ (by omega)]

end Packed674.BEEP
