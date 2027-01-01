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
  simp only [tail,tailWeight,m2B_mul,sumRangeFE2_eq,sum_mul]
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

theorem stateDigitsSum (a b : List FE2) (ha : a.length ≤ 8) (hb : b.length ≤ 8) :
    digitPair 8 a b = ∑ i ∈ range 256, (table a).read i * (table b).read i := by
  have h := Placement.lowPair_eq id (fun _ _ => rfl) 8 0 0 a b
  simp only [id_eq,Nat.mul_zero,Nat.add_zero,List.drop_eq_nil_of_le ha,
    List.drop_eq_nil_of_le hb,eqAtF,mul_one] at h
  simp only [digitPair_eq,table_eq,eqAtFB_eq]
  exact h.symm

theorem stateHighPair (col top : Nat → FE2) (poly : Array FE2) (j i : Nat) (hi : i < 2) :
    (highTable col top poly).read (2*j+i) = top i * coreAt col poly j := by
  simp only [highTable_eq,coreAt,m2B_mul]
  rw [show (2*j+i)/194 = j/97 by omega,show (2*j+i)%2=i by omega,
    show (2*j+i)%194/2=j%97 by omega]
  ac_rfl

theorem statePacked (p : List FE2) (top hi core : Nat → FE2)
    (lo pad : FE2) (l : Nat)
    (pair : ∀ j i : Nat, i < 2 → hi (2*j+i) = top i * core j) :
    (∑ i ∈ range 5,
      (let x := lo * ((table (p.take 1)).read 0 * top 0 +
        (table (p.take 1)).read 1 * top 1) * (table (p.drop 1)).read i
       if i = 4 then x + pad * top 1 else x) * core (5*l+i)) =
    lo * (∑ j ∈ range 10, (table p).read j * hi (10*l+j)) + pad * hi (10*l+9) := by
  rw [show 10 = 2*5 by decide, sum_range_mulW 2 5, mul_sum,
    show 2*5*l+9=2*(5*l+4)+1 by omega,pair _ 1 (by decide)]
  simp only [table_eq,eqAtFB_eq]
  have base (i : Nat) :
      lo * (eqAtF (p.take 1) 0 * top 0 + eqAtF (p.take 1) 1 * top 1) *
        eqAtF (p.drop 1) i * core (5*l+i) =
      lo * (∑ j ∈ range 2, eqAtF p (j+2*i) * hi (10*l+(j+2*i))) := by
    rw [sum_range_succ,sum_range_one,Nat.zero_add, Nat.add_comm 1 (2*i),
      Placement.eqEven,Placement.eqOdd, show 10*l+2*i=2*(5*l+i)+0 by omega,
      show 10*l+(2*i+1)=2*(5*l+i)+1 by omega,pair _ 0 (by decide),pair _ 1 (by decide)]
    ring
  have zz : pad * (top 1 * core (5*l+4)) =
      ∑ i ∈ range 5, if i = 4 then (pad * top 1) * core (5*l+i) else 0 := by
    rw [sum_ite_eq']
    simp [mul_assoc]
  rw [zz,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← base i]
  split <;> simp only [add_mul,add_zero]

theorem state_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow) (l : Nat) (hl : l < 150) :
    (state (make eq t) (row p c)).read l =
      ∑ i ∈ range 3712, src (row p c) i * dst (make eq t) (2560*l + min i 2559) := by
  rw [← state_formula]
  let r := row p c
  let v := make eq t
  let z := FaceTwist.applyTwist t
  let ws := eq.alphas.toList.map z
  let col := (table (ws.take 4)).read
  let poly := eq.poly.map z
  have h : v.stateLow.length ≤ 8 := by simp [v,make]
  change dotGFArr (prepareGather 5 (stateWeights v r)) (prepareGather 750 (coreAt col poly))
    0 (5*l) 5 = _
  rw [gather_sum _ _ _ _ _ _ _ (by decide) (by omega)]
  simp only [stateWeights,stateWeightsBuilt,fillStateWeights,Nat.zero_add,m2B_mul]
  rw [stateDigitsSum (r.statePoint.take 8) v.stateLow (by simp) h]
  exact statePacked (r.statePoint.drop 8) v.stateTop v.high (coreAt col poly)
    (∑ i ∈ range 256, r.digit i * v.low i) (tail r * v.low 255) l (stateHighPair col v.stateTop poly)

theorem laneState_eq (eq : Equation) (t : Nat) (r : Row) (top : Bool) (l : Nat) (hl : l < 25) :
    (laneState (make eq t) r top).read l =
      let start := if top then 0 else 1
      sumRangeFE2 (6-start) fun m =>
        m2B (r.col.seg.getD (m+start) 0) ((state (make eq t) r).read (25*m+l)) := by
  let v := make eq t
  let start := if top then 0 else 1
  have hc : v.laneCore = Kernel.columns (prepareGather 750 (fun j => v.stateCore (laneIndex j))) := rfl
  change (laneState v r top).read l =
    sumRangeFE2 (6-start) (fun m => m2B (r.col.seg.getD (m+start) 0) ((state v r).read (25*m+l)))
  simp only [laneState,laneReader,cache_eq,hc,Kernel.dot_eq,sumRangeFE2_eq,state,stateWeights,m2B_mul]
  rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega),sum_range_mulW]
  refine sum_congr rfl fun m hm => ?_
  have h := mem_range.mp hm
  rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega),mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  simp only [Nat.zero_add,show (i+5*m)/5=m by omega,show (i+5*m)%5=i by omega,
    show laneIndex (30*l+(i+5*m)) = 5*(25*m+l)+i by unfold laneIndex; omega,mul_assoc]
  rfl

end Trial.Entry.Capture.Sponge
