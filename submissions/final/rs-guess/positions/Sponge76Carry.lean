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

def read16 (g : Groups) (n : Nat) := g.digit (n%16) * g.page (n/16)

theorem read16_eq (x : List FE2) (f : Nat → FE2) (base count n : Nat) :
    read16 (groups x f base count) n = eqAtFB x (n%256) * f (n/256) := by
  simp only [read16,groups,fillGroups,table_eq,m2B_mul,eqAtFB_eq,← mul_assoc,
    show n/16/16 = n/256 by omega]
  congr 1
  by_cases hx : 4 ≤ x.length
  · have hs := eqAtF_append (x.take 4) (x.drop 4) (n%256)
    rw [List.take_append_drop,eqAtF_mod (x.take 4),
      show (x.take 4).length = 4 by simp [hx],
      show n%256%2^4=n%16 by omega,show n%256/2^4=n/16%16 by omega] at hs
    exact hs.symm
  · rw [List.take_of_length_le (by omega),List.drop_eq_nil_of_le (by omega),
      eqAtF_nil,mul_one,eqAtF_mod x (n%16),eqAtF_mod x (n%256)]
    congr 1
    generalize x.length = k at *
    interval_cases k <;> omega

theorem source16 (p : List FE2) (c : LaneRow) (n : Nat) :
    read16 (row p c).input n = src (row p c) n := by
  simp only [row,src,read16_eq,table_eq]

theorem dest16 (eq : Equation) (t n : Nat) :
    read16 (make eq t).input n = dst (make eq t) n := by
  simp only [make,dst,read16_eq,table_eq]

set_option maxHeartbeats 950000 in
theorem aligned_eq (u v : Groups)
    (hu : u.digits = prepareGather 16 u.digit)
    (hv : v.digits = prepareGather 16 v.digit)
    (hp : u.pages = prepareGather 27 (fun j => u.page (128+j)))
    (hq : v.pages = prepareGather 480 (fun j => v.page (35865+j)))
    (d : Nat) (hd : 573840 ≤ d) (he : d ≤ 581052) :
    aligned u v d = ∑ j ∈ range 432, read16 u (2048+j) * read16 v (d+j) := by
  simp only [aligned,hu,hv,hp,hq,m2B_mul]
  rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega),
    gather_sum _ _ _ _ _ _ _ (by omega) (by omega),
    gather_sum _ _ _ _ _ _ _ (by omega) (by omega),
    gather_sum _ _ _ _ _ _ _ (by omega) (by omega),
    show (432:Nat) = 16*27 by decide,sum_range_mulW,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => lhs; arg 1; rw [show 16=(16-d%16)+d%16 by omega]
  rw [sum_range_add,sum_mul,sum_mul]
  apply congrArg₂ (·+·)
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [Nat.zero_add,read16]
    rw [
      show (2048+(i+16*j))%16 = i by omega,
      show (2048+(i+16*j))/16 = 128+j by omega,
      show (d+(i+16*j))%16 = d%16+i by omega,
      show (d+(i+16*j))/16 = 35865+(d/16-35865+j) by omega]
    exact mul_mul_mul_comm _ _ _ _
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [Nat.zero_add,read16]
    rw [
      show (2048+(16-d%16+i+16*j))%16 = 16-d%16+i by omega,
      show (2048+(16-d%16+i+16*j))/16 = 128+j by omega,
      show (d+(16-d%16+i+16*j))%16 = i by omega,
      show (d+(16-d%16+i+16*j))/16 = 35865+(d/16-35865+1+j) by omega]
    exact mul_mul_mul_comm _ _ _ _

set_option maxHeartbeats 1200000 in
theorem pageRead_eq (u v : Groups) (high : Nat → FE2)
    (hu : u.pages = prepareGather 27 (fun j => u.page (128+j)))
    (hv : v.pages = prepareGather 480 (fun j => v.page (35865+j)))
    (hm : v.middleDigits = prepareGather 16 v.middle)
    (he : ∀ i, v.page i = m2B (v.middle (i%16)) (high (i/16)))
    (j : Nat) (hj : 35865 ≤ j) (hb : j ≤ 36318) :
    pageRead (pageBank u v) high j = dotGFArr u.pages v.pages 0 (j-35865) 27 := by
  let n := 16-j%16
  let m := min 16 (27-n)
  have hn : n ≤ 16 := by unfold n; omega
  have hn' : 1 ≤ n := by unfold n; omega
  have hm' : m ≤ 16 := by unfold m; omega
  have hnm : n+m ≤ 27 := by unfold m; omega
  have hl : 27-(n+m) ≤ 16 := by unfold m; omega
  have split (a b k : Nat) (h : a+b ≤ 27) (h' : k+b ≤ 16)
      (z : Nat) (hz : b = 0 ∨ j+a = 16*z+k) :
      dotGFArr u.pages v.middleDigits a k b * high z =
        ∑ i ∈ range b, u.page (128+(a+i)) * v.page (j+(a+i)) := by
    rw [hu,hm,gather_sum _ _ _ _ _ _ _ h h',sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [he,show (j+(a+i))%16 = k+i by omega, show (j+(a+i))/16 = z by omega,
      m2B_mul,mul_assoc]
  have h1 := split 0 n (j%16) (by omega) (by unfold n; omega) (j/16) (by omega)
  have h2 := split n m 0 hnm (by omega) (j/16+1) (by unfold n; omega)
  have h3 := split (n+m) (27-(n+m)) 0 (by omega) (by omega) (j/16+2)
    (by unfold m n; omega)
  have tot : dotGFArr u.pages v.pages 0 (j-35865) 27 =
      ∑ i ∈ range 27, u.page (128+i) * v.page (j+i) := by
    rw [hu,hv,gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.zero_add,show 35865+(j-35865+i) = j+i by omega]
  have ht := sum_range_add (fun i => u.page (128+i) * v.page (j+i)) (n+m) (27-(n+m))
  rw [Nat.add_sub_of_le hnm,sum_range_add] at ht
  simp only [Nat.zero_add] at h1
  simp only [pageRead,pageBank,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left (Nat.mod_lt j (by decide : 0 < 16)),Option.getD_some,pageSums,m2B_mul]
  rw [tot,ht,← h1,← h2,← h3]
  split
  · next le =>
      have hz : 27-(n+m) = 0 := by unfold m n; omega
      rw [hz,dotGFArr_eq _ _ (n+m) 0 0,sumU_eq]
      simp; rfl
  · rfl

theorem alignedFast_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow)
    (d : Nat) (hd : 573852 ≤ d) (he : d ≤ 581052) :
    alignedFast (row p c).input (make eq t).input (make eq t).high d =
      aligned (row p c).input (make eq t).input d := by
  have h := pageRead_eq (row p c).input (make eq t).input (make eq t).high
    rfl rfl rfl (fun _ => rfl)
  unfold alignedFast aligned
  dsimp only
  rw [h (d/16) (by omega) (by omega),h (d/16+1) (by omega) (by omega),
    show d/16+1-35865 = d/16-35865+1 by omega]

theorem input_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow) (l : Nat)
    (len : eq.alphas.size = 12) (hl : l < 17) :
    inputX (make eq t) (row p c) l = ∑ i ∈ range 449,
      src (row p c) (2038+i) * dst (make eq t) (573842+450*l+i) := by
  have piece := shifted_eq (make eq t) (row p c) (fun i => low_periodic eq t i len) rfl rfl
  have middle := aligned_eq (row p c).input (make eq t).input rfl rfl rfl rfl
    (573842+450*l+10) (by omega) (by omega)
  simp only [source16,dest16] at middle
  dsimp only [inputX]
  rw [alignedFast_eq eq t p c (573842+450*l+10) (by omega) (by omega)]
  rw [piece 2038 _ 10 (by decide),middle,piece 2480 _ 7 (by decide),
    show (449:Nat)=10+432+7 by decide,sum_range_add,sum_range_add]
  simp only [← Nat.add_assoc]

theorem previousWeights_eq (v : View)
    (ht : v.tiles = prepareGather 250 (fun i => v.high (1250+i)))
    (full : Nat → FE2) (last sig : FE2) (l : Nat) (hl : l < 25) :
    dotGFArr (prepareGather 10 (priorDigit full last sig)) v.tiles 0 (10*l) 10 =
      dotGFArr (prepareGather 7 full) v.tiles 0 (10*l) 7 +
        last * v.high (1250+10*l+7) + sig * v.high (1250+10*l+9) := by
  rw [ht,gather_sum 10 250 _ _ 0 _ 10 (by decide) (by omega),
    gather_sum 7 250 _ _ 0 _ 7 (by decide) (by omega),
    sum_range_succ (n := 9),sum_range_succ (n := 8),sum_range_succ (n := 7)]
  simp only [priorDigit,Nat.zero_add,← Nat.add_assoc 1250]
  norm_num
  apply sum_congr rfl
  intro i hi
  simp [mem_range.mp hi]

theorem previous_eq (v : View) (r : Row)
    (hm : v.mirror = prepareGather 512 v.low)
    (ht : v.tiles = prepareGather 250 (fun i => v.high (1250+i)))
    (hs : r.digit = eqAtFB (r.statePoint.take 8))
    (hv : v.low = eqAtFB v.stateLow)
    (hd : r.digits = prepareGather 256 r.digit)
    (l : Nat) (hl : l < 25) :
    (previous v r).read l =
      (∑ i ∈ range 2037, src r (1+i) * dst v (2560*(125+l)+i)) +
      (∑ i ∈ range 31, src r (2438+i) * dst v (2560*(125+l)+2437+i)) := by
  have split245 :
      dotGFArr r.digits v.mirror 1 0 245 + dotGFArr r.digits v.mirror 246 245 10 =
      dotGFArr r.digits v.mirror 1 0 255 := by
    rw [hd,hm,gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
      gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
      gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
      show (255:Nat)=245+10 by decide,sum_range_add]
    simp only [Nat.zero_add,← Nat.add_assoc]
  have shiftedPair : (Carry.pair 8 (r.statePoint.take 8) v.stateLow).2 =
      dotGFArr r.digits v.mirror 1 0 255 := by
    rw [Carry.pair_eq,hd,hm,gather_sum _ _ _ _ _ _ _ (by decide) (by decide)]
    simp only [hs,hv,eqAtFB_eq,Nat.zero_add,Nat.add_comm 1]
    rfl
  have prefix245 := eq_sub_of_add_eq split245
  simp only [previous,priorTiles,previousWeights_eq v ht _ _ _ l hl,shiftedPair,← prefix245,m2B_mul]
  simp only [hd,hm,ht]
  rw [gather_sum 256 512 _ _ 1 0 255 (by decide) (by decide),
    gather_sum 7 250 _ _ 0 _ 7 (by decide) (by omega),
    gather_sum 256 512 _ _ 1 0 245 (by decide) (by decide),
    gather_sum 256 512 _ _ 134 133 31 (by decide) (by decide)]
  simp only [← Nat.add_assoc 1250]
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
