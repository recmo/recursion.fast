import Sponge76Route

namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Packed674.BEEP
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def src (r : Row) (i : Nat) := r.digit (i%256) * r.page (i/256)
def dst (v : View) (n : Nat) := v.low (n%256) * v.high (n/256)

theorem src_eq (p : List FE2) (c : LaneRow) (h : p.length = 12) (i : Nat) :
    src (row p c) i = eqAtFB p i := by
  have hw : (p.take 8).length = 8 := by simp [h]
  have hs := eqAtF_append (p.take 8) (p.drop 8) i
  rw [List.take_append_drop,eqAtF_mod (p.take 8),hw] at hs
  simp only [src,row,table_eq,eqAtFB_eq]
  exact hs.symm

theorem src_tile (r : Row) (i j : Nat) (hi : i < 256) :
    src r (i+256*j) = r.digit i * r.page j := by
  rw [src,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.add_mul_div_left _ _ (by decide : 0 < 256),
    Nat.div_eq_of_lt hi,Nat.zero_add]

theorem dst_tile (v : View) (i j : Nat) (hi : i < 256) :
    dst v (i+256*j) = v.low i * v.high j := by
  rw [dst,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.add_mul_div_left _ _ (by decide : 0 < 256),
    Nat.div_eq_of_lt hi,Nat.zero_add]

theorem tail_eq (r : Row) :
    tail r = ∑ i ∈ range 1152, src r (2560+i) := by
  rw [show 1152=256*4+128 by decide,sum_range_add,sum_range_mulW]
  simp only [tail,m2B_mul,sumRangeFE2_eq,sum_mul]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [show 2560+(i+256*j)=i+256*(10+j) by omega,src_tile r i _ (mem_range.mp hi),mul_comm]
  · rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [show 2560+(256*4+i)=i+256*14 by omega,src_tile r i _ (by have := mem_range.mp hi; omega),mul_comm]

theorem state_formula (v : View) (r : Row) (l : Nat) :
    (∑ i ∈ range 256, r.digit i * v.low i) *
      (∑ j ∈ range 10, r.page j * v.high (10*l+j)) +
      tail r * v.low 255 * v.high (10*l+9) =
    ∑ i ∈ range 3712, src r i * dst v (2560*l + min i 2559) := by
  rw [show 3712=256*10+1152 by decide,sum_range_add,sum_range_mulW]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    have := mem_range.mp hj
    rw [min_eq_left (by omega : i+256*j ≤ 2559),
      show 2560*l+(i+256*j)=i+256*(10*l+j) by omega,src_tile _ _ _ h,dst_tile _ _ _ h]
    ac_rfl
  · rw [tail_eq,sum_mul,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [min_eq_right (by omega : 2559 ≤ 256*10+i),
      show 2560*l+2559=255+256*(10*l+9) by omega,dst_tile _ _ _ (by decide),mul_assoc]

theorem state_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow) (l : Nat) (hl : l < 150) :
    (state (make eq t) (row p c)).read l =
      ∑ i ∈ range 3712, src (row p c) i * dst (make eq t) (2560*l + min i 2559) := by
  rw [← state_formula]
  let a := row p c
  let v := make eq t
  unfold state
  simp only [m2B_mul]
  rw [show (row p c).digits = prepareGather 256 a.digit by rfl,
    show (row p c).pages = prepareGather 16 a.page by rfl,
    show (make eq t).mirror = prepareGather 512 v.low by rfl,
    show (make eq t).tiles = prepareGather 1500 v.high by rfl,
    gather_sum _ _ _ _ _ _ _ (by omega) (by omega),gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
  simp only [Nat.zero_add]
  rfl

end Trial.Entry.Capture.Sponge
