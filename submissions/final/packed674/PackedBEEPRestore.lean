import PackedBEEPSuffix
import PackedBEEPDelta

namespace Packed674.BEEP
open Lvm Lvm6 Lvm6.Balanced LeanVM.Parameters LeanVM.Protocol.Whir
set_option maxHeartbeats 500000

theorem restore_eq {x : FK} {cs : Array (FE2 × FE2)} {poly : Array FE2} {wire row : ByteArray}
    (h : restore x cs poly wire = some row) :
    (foldRow x cs (Array.ofFn fun i : Fin 16 => readE row (16*i.val))).toE2 = (eval132 x poly).toE2 := by
  by_cases ok : wire.size = 240 ∧ cs.size = 4 ∧ poly.size = 132
  case neg => simp [restore,guard,ok] at h
  let a := (Array.ofFn fun i : Fin 15 => readE wire (16*i.val)).push 0
  let delta := eval132 x poly + foldRow x cs a
  have he : wire ++ bytesE delta = row := by simpa [restore,guard,ok,delta,a] using h
  rw [← he,row_eq]
  rw [fold_delta x delta.toE2 _ 4 (by simpa using ok.2.1) a _ (by simp [a]) (by simp)]
  · rw [← row_eq]
    simp only [delta,FE2.toE2_add]
    rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  · intro i hi
    rw [getElem!_pos _ _ (by simpa using hi),Array.getElem_ofFn,getElem!_pos _ _ (by simpa [a] using hi)]
    by_cases hz : i = 15
    · subst i
      simp only [a,Array.getElem_push,Array.size_ofFn,show ¬ 15 < 15 by decide,
        dite_false,FE2.toE2_zero,zero_add,show 15+1 = (2:Nat)^4 by decide,ite_true]
      rw [show 16*15 = wire.size by omega, read_suffix]
    · have hlt : i < 15 := by norm_num at hi; omega
      simp only [a,Array.getElem_push,Array.size_ofFn,hlt,dite_true,Array.getElem_ofFn,
        ite_eq_right (by norm_num; omega : i+1 ≠ (2:Nat)^4),add_zero]
      simp only [readE,little_append wire _ (16*i) (by omega),little_append wire _ (16*i+8) (by omega)]

end Packed674.BEEP
