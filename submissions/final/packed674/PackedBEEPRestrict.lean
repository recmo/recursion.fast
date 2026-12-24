import PackedBEEPLane

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis Adaptive
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def woven (ws : List FE2) (v : Nat → E2) (i : Nat) :=
  laneProduct ws (laneBits 4 (i%16)) * v (i/16)

def restricted (z : E2) (p n : Nat) (v : Nat → E2) :=
  ∑ i ∈ range (2^n), v i * atom z (2^p*i)

theorem restricted_zero (z : E2) (n : Nat) (v : Nat → E2) :
    restricted z 0 n v = (message (2^n) v).eval z := by
  simp only [restricted,pow_zero,one_mul,message_at]

theorem restricted_woven (z : E2) (p n : Nat) (hp : p+4 ≤ 64)
    (ws : List FE2) (len : ws.length = 4) (v : Nat → E2) :
    restricted z p (4+n) (woven ws v) = laneScale z p ws * restricted z (p+4) n v := by
  rw [restricted,restricted,pow_add,show (2:Nat)^4*2^n = 2^n*16 from Nat.mul_comm _ _,
    E2V.sum_range_mulK,← lane_dot z p 4 hp ws len,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun r hr => ?_
  have h : r < 16 := mem_range.mp hr
  have shift : 2^p*(16*i+r) = 2^(p+4)*i + 2^p*r := by rw [pow_add]; ring
  have lt : 2^p*r < 2^(p+4) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left h (by positivity)
  rw [woven,show (16*i+r)%16 = r by omega,show (16*i+r)/16 = i by omega,shift,atom_gap _ _ _ _ lt]
  ring

theorem laneScale_append (z : E2) (p : Nat) (as bs : List FE2) :
    laneScale z p (as++bs) = laneScale z p as * laneScale z (p+as.length) bs := by
  unfold laneScale
  rw [List.length_append,prod_range_add]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun i hi => ?_)
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (mem_range.mp hi)]
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,add_assoc]

theorem terminal_term (t : Term) (alphas poly : Array FE2) (hp : 128 ≤ poly.size)
    (ws : List FE2) (hs : t.skip = ws.length) (hb : ws.length+7 ≤ 16)
    (ha : ∀ i < ws.length, alphas[12-t.skip+i]! = ws.getD i 0) :
    (t.final alphas poly).toE2 = t.scale.toE2 * (laneScale t.z.toE2 0 ws *
      restricted t.z.toE2 t.skip 7 (highE poly)) := by
  rw [term_eq t alphas poly (by omega) hp,← mul_assoc]
  have e : scale t.z.toE2 (fun i => alphas[12-t.skip+i]!.toE2) t.skip = laneScale t.z.toE2 0 ws := by
    rw [scale,laneScale]
    refine prod_congr (congrArg range hs) fun i hi => ?_
    have lt := mem_range.mp hi
    rw [ha i (by omega),zero_add]
  rw [e]
  rfl

end
end Packed674.BEEP
