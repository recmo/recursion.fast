import UnifiedDotState

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000


/-- The carry out of a seven-bit digit has at most step+1 possible
    values. Cache the contribution of the high digit for each carry. -/
def strideDot (r lo hi : List FE2) (vs : Array FE2) (a step : Nat) : FE2 :=
  let rh := r.drop 7
  let rl := r.take 7
  let carries := Array.ofFn fun q : Fin (step+1) =>
    sumRangeFE2 16 fun t => eqAtFB rh t * pageDot hi vs (a/128+q.val+step*t)
  sumRangeFE2 128 fun u =>
    let w := a+step*u
    eqAtFB rl u * eqAtFB lo (w%128) * carries.getD (w/128-a/128) 0

theorem strideDot_eq (r lo hi : List FE2) (vs : Array FE2) (a step : Nat)
    (hr : 7 ≤ r.length) (hlo : lo.length = 7) :
    strideDot r lo hi vs a step =
      dot7 (fun p => stride r p a step 11) lo hi vs.toList := by
  simp only [stride_eq, strideDot, sumRangeFE2_eq,eqAtFB_eq]
  rw [dot_sum (2^11) (fun x p => eqAtF r x * eqAtF p (a+step*x)),
    show (2:Nat)^11 = 128*16 by decide,sum_range_mulW,sum_comm]
  refine sum_congr rfl fun u hu => ?_
  have h := mem_range.mp hu
  have hm := Nat.mul_le_mul_left step (show u ≤ 127 by omega)
  have hc : (a+step*u)/128-a/128 < step+1 := by omega
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn, dite_eq_left hc,Option.getD_some,
    show a/128+((a+step*u)/128-a/128) = (a+step*u)/128 by omega,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have ha : a+step*(u+128*t) = (a+step*u)%128+128*((a+step*u)/128+step*t) := by
    rw [mul_add 128,← add_assoc, Nat.mod_add_div]
    ring
  rw [dot7_scale,← eq_ysplit r 7 (u+128*t) hr,show (2:Nat)^7 = 128 by decide,
    show (u+128*t)%128=u by omega,show (u+128*t)/128=t by omega,ha,
    dot_page _ _ _ hlo _ _ (Nat.mod_lt _ (by decide))]
  ac_rfl

/-- All 17 signature lanes share the same four low-address windows. -/
def sigDot (r lo hi : List FE2) (vs : Array FE2) : Nat → FE2 :=
  let cache := Array.ofFn fun q : Fin 4 =>
    sumRangeFE2 449 fun i => if (60+i)/128 = q.val then
      eqAtFB r (2052+i) * eqAtFB lo ((60+i)%128) else 0
  fun l => ∑ q : Fin 4, cache[q.val]'(by simp [cache]) * pageDot hi vs (7936+4*l+q.val)

theorem sigDot_eq (r lo hi : List FE2) (vs : Array FE2) (l : Nat) (hlo : lo.length = 7) :
    sigDot r lo hi vs l = dot7 (fun p => pairedRun 32 r p 2052 (xAddr 0 l) 449) lo hi vs.toList := by
  simp only [pairedRun_eq]
  change sigDot r lo hi vs l =
    dot7 (fun p => sumRangeFE2 449 (fun i => eqAtFB r (2052+i)*eqAtFB p (xAddr 0 l+i))) lo hi vs.toList
  simp only [sigDot,sumRangeFE2_eq,eqAtFB_eq,Array.getElem_ofFn,sum_mul]
  rw [sum_comm,dot_sum 449 (fun i p => eqAtF r (2052+i)*eqAtF p (xAddr 0 l+i))]
  refine sum_congr rfl fun i hi' => ?_
  have h := mem_range.mp hi'
  rw [sum_eq_single (⟨(60+i)/128,by omega⟩ : Fin 4)]
  · simp only [↓reduceIte]
    rw [dot7_scale,show xAddr 0 l+i = (60+i)%128 + 128*(7936+4*l+(60+i)/128) by
      unfold xAddr xBase; omega, dot_page _ _ _ hlo _ _ (Nat.mod_lt _ (by decide)),mul_assoc]
  · intro j _ hn
    rw [ite_eq_right (show (60+i)/128 ≠ j.val from fun he => hn (Fin.ext he.symm)),zero_mul]
  · simp

def gather (lo hi : List FE2) (vs : Array FE2) (a : Nat) :=
  eqAtFB lo a * pageDot hi vs (a/128)

theorem gather_eq (lo hi : List FE2) (vs : Array FE2) (a : Nat) (hlo : lo.length = 7) :
    gather lo hi vs a = dot7 (fun p => eqAtFB p a) lo hi vs.toList := by
  simp only [gather,pageDot,eqAtFB_eq,dot_at,hlo,mul_assoc]
  rfl

def readDot (lo hi : List FE2) (vs : Array FE2) : Read → FE2
  | .tap i => gather lo hi vs i
  | .const _ => 0
  | .add a b => readDot lo hi vs a + readDot lo hi vs b

theorem readDot_eq (lo hi : List FE2) (vs : Array FE2) (a : Read) (hlo : lo.length = 7) :
    readDot lo hi vs a = dot7 (fun p => a.linear p) lo hi vs.toList := by
  induction a with
  | tap i => exact gather_eq lo hi vs i hlo
  | const _ => simp [readDot,Read.linear,dot7,sumR_eq_sum']
  | add a b ha hb => simp only [readDot,Read.linear,ha,hb,dot7_add]

theorem dot7_sub (a b : List FE2 → FE2) (lo hi s : List FE2) :
    dot7 (fun x => a x - b x) lo hi s = dot7 a lo hi s - dot7 b lo hi s := by
  simp only [dot7,sumR_eq_sum',sub_mul,sum_sub_distrib]

def inputDot (r lo hi : List FE2) (vs : Array FE2) : Nat → FE2 :=
  let sig := sigDot r lo hi vs
  fun l =>
    let a := yAddr 0 l - 1
    strideDot r lo hi vs a 1 - eqAtFB r 0 * gather lo hi vs a +
      sumRangeFE2 4 (fun i => eqAtFB r (2048+i) * gather lo hi vs (a+(2048+i))) +
      sumRangeFE2 31 (fun i => eqAtFB r (2452+i) * gather lo hi vs (a+(2452+i))) +
      if l < 17 then
        strideDot r lo hi vs (streamBase+l) 17 +
          sumRangeFE2 4 (fun i => eqAtFB r (2048+i) * readDot lo hi vs (messageRead (2048+i) l)) +
          sig l
      else 0

theorem inputDot_eq (r lo hi : List FE2) (vs : Array FE2) (l : Nat)
    (hr : 7 ≤ r.length) (hlo : lo.length = 7) :
    inputDot r lo hi vs l = dot7 (fun p => inputOpt r p l) lo hi vs.toList := by
  have hzero : dot7 (fun _ => 0) lo hi vs.toList = 0 := by simp [dot7,sumR_eq_sum']
  by_cases hl : l < 17 <;>
    simp only [inputDot,inputOpt,continuationOpt,messageOpt,hl,↓reduceIte,dot7_add,dot7_sub,
      dot7_scale,hzero,strideDot_eq _ _ _ _ _ _ hr hlo,gather_eq _ _ _ _ hlo,
      readDot_eq _ _ _ _ hlo,sigDot_eq _ _ _ _ _ hlo,sumRangeFE2_eq,dot_sum]

end Packed674.Unified.Terminal.Grid
