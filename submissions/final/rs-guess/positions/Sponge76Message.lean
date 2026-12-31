import Sponge76Rows

namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Packed674.BEEP
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem bound_digit (l q i : Nat) (hi : i < bound l (q+1) - bound l q) :
    bound l q + i < 256 ∧ (234 + 17*(bound l q+i) + l)/256 = q := by
  unfold bound at *
  omega

theorem partition (l : Nat) (f : Nat → FE2) (n : Nat) :
    ∑ i ∈ range (bound l n), f i =
      ∑ q ∈ range n, ∑ i ∈ range (bound l (q+1)-bound l q), f (bound l q+i) := by
  induction n with
  | zero =>
    have hz : bound l 0 = 0 := by unfold bound; omega
    simp [hz]
  | succ n ih =>
    have le : bound l n ≤ bound l (n+1) := by unfold bound; omega
    rw [sum_range_succ,← ih,← sum_range_add,Nat.add_sub_of_le le]

theorem msg_full (v : View) (r : Row)
    (hp : ∀ i, v.low i = v.low (i%256))
    (l : Nat) (hl : l < 17) :
    (∑ q ∈ range 18, (∑ j ∈ range 8, r.page j * v.high (2103+q+17*j)) *
      ∑ i ∈ range (bound l (q+1)-bound l q),
        r.digit (bound l q+i) * v.low (234+17*(bound l q+i)+l)) =
      ∑ i ∈ range 2048, src r i * dst v (538602+17*i+l) := by
  have he : bound l 18 = 256 := by unfold bound; omega
  rw [show (2048:Nat)=256*8 by decide,sum_range_mulW,sum_comm (f := fun j i =>
    src r (i+256*j) * dst v (538602+17*(i+256*j)+l))]
  have part := partition l (fun i => ∑ j ∈ range 8,
    src r (i+256*j) * dst v (538602+17*(i+256*j)+l)) 18
  rw [he] at part
  rw [part]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨le,pos⟩ := bound_digit l q i (mem_range.mp hi)
  let a := bound l q+i
  have dx : 538602+17*(a+256*j)+l =
      (234+17*a+l)%256+256*(2103+q+17*j) := by unfold a; omega
  rw [src_tile _ _ _ le,dx,dst_tile _ _ _ (Nat.mod_lt _ (by decide)),hp (234+17*a+l)]
  ac_rfl

theorem msg_part (v : View) (r : Row)
    (hp : ∀ i, v.low i = v.low (i%256)) (l : Nat) (hl : l < 17) :
    let off := if l < 14 then 246 else 245
    r.page 7 * v.high (2103+17+17*7) *
      (∑ i ∈ range (256-off), r.digit (off+i) * v.low (234+17*(off+i)+l)) =
      ∑ i ∈ range (256-off), src r (1792+off+i) * dst v (538602+17*(1792+off+i)+l) := by
  dsimp only
  let off := if l < 14 then 246 else 245
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : i < 256-off := mem_range.mp hi
  have offval : off=246 ∨ off=245 := by unfold off; split <;> simp
  have dx : 538602+17*(1792+off+i)+l =
      (234+17*(off+i)+l)%256+256*(2103+17+17*7) := by omega
  rw [dx,dst_tile _ _ _ (Nat.mod_lt _ (by decide)),hp (234+17*(off+i)+l),
    show 1792+off+i = off+i+256*7 by omega,src_tile _ _ _ (by omega)]
  unfold off
  ac_rfl

theorem message_eq (v : View) (r : Row)
    (hp : ∀ i, v.low i = v.low (i%256))
    (hd : r.digits = prepareGather 256 r.digit)
    (hh : r.pages = prepareGather 16 r.page)
    (hm : v.streamLow = prepareGather (17*256) (fun j => v.low (234+17*(j%256)+j/256)))
    (hs : v.streamHigh = prepareGather (18*8) (fun j => v.high (2103+j/8+17*(j%8))))
    (l : Nat) (hl : l < 17) :
    (message v r).read l =
      ∑ i ∈ range (if l < 14 then 2038 else 2037),
        src r i * dst v (538602+17*i+l) := by
  have high (q : Nat) (hq : q < 18) :
      dotGFArr r.pages v.streamHigh 0 (8*q) 8 =
        ∑ j ∈ range 8, r.page j * v.high (2103+q+17*j) := by
    rw [hh,hs,gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    simp only [Nat.zero_add,show (8*q+j)/8=q by omega,show (8*q+j)%8=j by omega]
  have low (i n : Nat) (hi : i+n ≤ 256) :
      dotGFArr r.digits v.streamLow i (256*l+i) n =
        ∑ j ∈ range n, r.digit (i+j) * v.low (234+17*(i+j)+l) := by
    rw [hd,hm,gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [show (256*l+i+j)/256 = l by omega,show (256*l+i+j)%256 = i+j by omega]
  let off := if l < 14 then 246 else 245
  have h : off ≤ 256 := by unfold off; split <;> decide
  let f := fun i => src r i * dst v (538602+17*i+l)
  have cut := sum_range_add f (1792+off) (256-off)
  rw [show 1792+off+(256-off)=2048 by omega] at cut
  rw [show (if l < 14 then 2038 else 2037) = 1792+off by unfold off; split <;> decide]
  simp only [message,cache_eq,m2B_mul,sumRangeFE2_eq]
  rw [low off (256-off) (by omega),msg_part v r hp l hl,sub_eq_iff_eq_add,
    ← cut,← msg_full v r hp l hl]
  refine sum_congr rfl fun q hq => ?_
  rw [high q (mem_range.mp hq),low _ _ (by unfold bound; omega)]

end Trial.Entry.Capture.Sponge
