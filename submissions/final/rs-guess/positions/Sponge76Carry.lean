import Sponge76Rows

namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Packed674.BEEP
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192

theorem shifted_eq (v : View) (r : Row)
    (hp : ∀ i, v.low i = v.low (i%256))
    (hm : v.mirror = prepareGather 512 v.low)
    (hd : r.digits = prepareGather 256 r.digit)
    (s d n : Nat) (hs : s%256+n ≤ 256) :
    shifted v r s d n = ∑ i ∈ range n, src r (s+i) * dst v (d+i) := by
  let m := min n (256-d%256)
  have cut : m ≤ n ∧ d%256+m ≤ 256 := by unfold m; omega
  have slice (offset count j : Nat) (bound : offset+count ≤ n)
      (page : ∀ i < count, (d+(offset+i))/256 = d/256+j) :
      r.page (s/256) * (v.high (d/256+j) *
        dotGFArr r.digits v.mirror (s%256+offset) (d%256+offset) count) =
      ∑ i ∈ range count, src r (s+(offset+i)) * dst v (d+(offset+i)) := by
    rw [hd,hm,gather_sum _ _ _ _ _ _ _ (by omega) (by omega),mul_sum,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    have low : (d%256+offset+i)%256 = (d+(offset+i))%256 := by
      rw [Nat.add_assoc,Nat.mod_add_mod]
    rw [src,dst,page i h,hp (d%256+offset+i),low,
      show (s+(offset+i))/256 = s/256 by omega,
      show (s+(offset+i))%256 = s%256+offset+i by omega]
    ac_rfl
  have first := slice 0 m 0 (by omega) (by intros; omega)
  simp only [Nat.zero_add,Nat.add_zero] at first
  unfold shifted
  simp only [m2B_mul]
  by_cases hn : m = n
  · rw [hn] at first
    simp only [show min n (256-d%256) = n from hn,ite_true,add_zero,first]
  · have second := slice m (n-m) 1 (by omega) (by unfold m at *; intros; omega)
    rw [ite_eq_right hn,mul_add,first,second,← sum_range_add,Nat.add_sub_of_le cut.1]

theorem input_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow) (l : Nat)
    (len : eq.alphas.size = 12) :
    inputX (make eq t) (row p c) l = ∑ i ∈ range 449,
      src (row p c) (2038+i) * dst (make eq t) (573842+450*l+i) := by
  let v := make eq t
  let r := row p c
  have piece := shifted_eq v r (fun i => low_periodic eq t i len) rfl rfl
  dsimp only [inputX]
  unfold v r at piece
  rw [piece 2038 _ 10 (by decide),piece 2048 _ 256 (by decide),piece 2304 _ 183 (by decide),
    show (449:Nat)=10+256+183 by decide,sum_range_add,sum_range_add]
  simp only [← Nat.add_assoc]

theorem previous_eq (v : View) (r : Row)
    (hm : v.mirror = prepareGather 512 v.low)
    (ht : v.tiles = prepareGather 1500 v.high)
    (hd : r.digits = prepareGather 256 r.digit)
    (l : Nat) (hl : l < 25) :
    (previous v r).read l =
      (∑ i ∈ range 2037, src r (1+i) * dst v (2560*(125+l)+i)) +
      (∑ i ∈ range 31, src r (2438+i) * dst v (2560*(125+l)+2437+i)) := by
  simp only [previous,hd,hm,ht,m2B_mul]
  rw [gather_sum 256 512 _ _ 1 0 255 (by decide) (by decide),
    gather_sum 7 1500 _ _ 0 _ 7 (by decide) (by omega),
    gather_sum 256 512 _ _ 1 0 245 (by decide) (by decide),
    gather_sum 256 512 _ _ 134 133 31 (by decide) (by decide)]
  rw [show (2037:Nat)=256*7+245 by decide,sum_range_add,sum_range_mulW]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine sum_congr rfl fun j _ => ?_
    rw [show (256:Nat) = 255+1 by decide,sum_range_succ (n := 255),add_mul,sum_mul,sum_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun i hi => ?_
      have h := mem_range.mp hi
      rw [show 1+(i+(255+1)*j)=1+i+256*j by omega,
          show 2560*(125+l)+(i+(255+1)*j)=i+256*(1250+10*l+j) by omega,
          src_tile _ _ _ (by omega),dst_tile _ _ _ (by omega),Nat.zero_add,Nat.zero_add]
      ac_rfl
    · rw [show 1+(255+(255+1)*j)=0+256*(j+1) by omega,
          show 2560*(125+l)+(255+(255+1)*j)=255+256*(1250+10*l+j) by omega,
          src_tile _ _ _ (by decide),dst_tile _ _ _ (by decide),Nat.zero_add]
      ac_rfl
  · rw [mul_sum,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [show 1+(256*7+i)=1+i+256*7 by omega,
        show 2560*(125+l)+(256*7+i)=i+256*(1250+10*l+7) by omega,
        src_tile _ _ _ (by omega),dst_tile _ _ _ (by omega),Nat.zero_add]
    ac_rfl
  · rw [mul_sum,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [show 2438+i=134+i+256*9 by omega,
        show 2560*(125+l)+2437+i=133+i+256*(1250+10*l+9) by omega,
        src_tile _ _ _ (by omega),dst_tile _ _ _ (by omega)]
    ac_rfl

end Trial.Entry.Capture.Sponge
