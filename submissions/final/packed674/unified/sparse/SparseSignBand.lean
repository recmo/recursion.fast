import SparseMessage

namespace Packed674.Unified.Terminal.Grid.Strides
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 240000

def sigBand (u v low : Pages) (a digits : Array GatherFactor) (n : Nat) :=
  if n = 128 then
    let x := dotGFArr a digits 4 60 68
    let y := dotGFArr a digits 72 0 56
    let z := dotGFArr a digits 0 56 72
    let t := dotGFArr a digits 0 56 69
    Array.ofFn fun q : Fin 4 =>
      if q.val = 0 then m2B (v 16) x else
        m2B (v (15+q.val)) y + m2B (v (16+q.val)) (if q.val = 3 then t else z)
  else
    Array.ofFn fun q : Fin 4 =>
      Stripes.slice (fun i => m2B (m2B (u (2052+i)) (v ((2052+i)/n))) (low ((60+i)%128))) q

theorem sigBand_eq (r : List FE2) (v low : Pages) :
    sigBand (cacheEq r) v low (prepareGather 128 (cacheEq r)) (prepareGather 128 low) (2^r.length) =
      Array.ofFn fun q : Fin 4 =>
        Stripes.slice (fun i => m2B (m2B (cacheEq r (2052+i)) (v ((2052+i)/2^r.length)))
          (low ((60+i)%128))) q := by
  unfold sigBand
  split
  next hn =>
    have hr : r.length = 7 := Nat.pow_right_injective (by decide : (1:Nat)<2) hn
    have hu := Stripes.eq_period r hr
    simp only [cacheEq_eq,hn,m2B_mul,Stripes.slice,sumRangeFE2_eq]
    rw [gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
      gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
      gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
      gather_sum _ _ _ _ _ _ _ (by decide) (by decide)]
    refine congrArg Array.ofFn (funext fun q => ?_)
    have hq := q.isLt
    by_cases hz : q.val = 0
    · simp only [hz,↓reduceIte,Nat.zero_add,Nat.mul_zero,Nat.zero_sub,mul_sum]
      change (∑ i ∈ range 68, _) = ∑ i ∈ range 68, _
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [hu (2052+i),show (2052+i)%128=4+i by omega,
        show (2052+i)/128=16 by omega,show (60+i)%128=60+i by omega]
      ac_rfl
    · let n := if q.val = 3 then 69 else 72
      have hn' : min 449 (128*(q.val+1)-60)-(128*q.val-60) = 56+n := by unfold n; split <;> omega
      rw [ite_eq_right hz,hn',sum_range_add]
      have ht (f : Nat → FE2) : (if q.val = 3 then ∑ i ∈ range 69, f i else
          ∑ i ∈ range 72, f i) = ∑ i ∈ range n, f i := by unfold n; split <;> rfl
      rw [ht,mul_sum,mul_sum]
      refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
      · have := mem_range.mp hi
        rw [hu (2052+(128*q.val-60+i)),show (2052+(128*q.val-60+i))%128=72+i by omega,
          show (2052+(128*q.val-60+i))/128=15+q.val by omega,
          show (60+(128*q.val-60+i))%128=0+i by omega]
        ac_rfl
      · have := mem_range.mp hi
        have hb : n ≤ 72 := by unfold n; split <;> decide
        rw [hu (2052+(128*q.val-60+(56+i))),show (2052+(128*q.val-60+(56+i)))%128=0+i by omega,
          show (2052+(128*q.val-60+(56+i)))/128=16+q.val by omega,
          show (60+(128*q.val-60+(56+i)))%128=56+i by omega]
        ac_rfl
  · rfl

end Packed674.Unified.Terminal.Grid.Strides

namespace Packed674.Unified.Terminal.Grid.Strides
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false

theorem bucket0 (u low : Pages) :
    m2B (u 0) (low 127) =
      sumRangeFE2 128 fun i =>
        if (127+i)/128 = 0 then m2B (u i) (low ((127+i)%128)) else 0 := by
  rw [sumRangeFE2_eq,sum_eq_single 0]
  · rfl
  · intro b _ h
    exact ite_eq_right (by omega)
  · simp

theorem bucket1 (u low : Pages) :
    dotGFArr (prepareGather 128 u) (prepareGather 128 low) 1 0 127 =
      sumRangeFE2 128 fun i =>
        if (127+i)/128 = 1 then m2B (u i) (low ((127+i)%128)) else 0 := by
  rw [gather_sum _ _ _ _ _ _ _ (by decide) (by decide),sumRangeFE2_eq,sum_range_succ' _ 127]
  simp only [show (127+0)/128 ≠ 1 by decide,↓reduceIte,add_zero,Nat.zero_add]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [ite_eq_left (by omega),show (127+(i+1))%128=i by omega,Nat.add_comm 1 i,m2B_mul]

end Packed674.Unified.Terminal.Grid.Strides
