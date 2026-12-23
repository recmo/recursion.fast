import UnifiedDotRuns

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

private theorem list_range_sum (f : Nat → FE2) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

private theorem prep_read (n : Nat) (f : Nat → FE2) (i : Nat) (h : i < n) :
    (prepareGather n f).getD i gf0 = prepareGatherFactor (f i) := by
  rw [prepareGather_eq_ofFn,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left h,Option.getD_some]

theorem gather_sum (n m : Nat) (f g : Nat → FE2) (a b k : Nat) (ha : a+k ≤ n) (hb : b+k ≤ m) :
    dotGFArr (prepareGather n f) (prepareGather m g) a b k =
      ∑ i ∈ range k, f (a+i)*g (b+i) := by
  rw [dotGFArr_eq,sumU_eq,Nat.sub_zero,← List.range_eq_range',list_range_sum]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [prep_read _ _ _ (by omega),prep_read _ _ _ (by omega),multiplyGatherFactors_eq,
    fin_m2U_eq]

/-- The state rows form a rectangular 150 by 20 window. The physical page
    table is shared by all conjugates and the two sponge endpoints. -/
def stateGather (r lo : List FE2) (ctx : DotContext) (pages : Array GatherFactor) : Nat → FE2 :=
  let low := lowPair id 7 r lo
  let tail := m2B (repeated r) (ctx.low 127)
  let weights := prepareGather 20 (cacheEq (r.drop 7))
  fun l => if l < 150 then
    m2B low (dotGFArr weights pages 0 (20*l) 20) + m2B tail (ctx.page (20*l+19))
  else stateRuns r lo ctx l

theorem stateGather_eq (r lo : List FE2) (ctx : DotContext) :
    stateGather r lo ctx (prepareGather 3000 ctx.page) = stateRuns r lo ctx := by
  funext l
  by_cases h : l < 150
  · simp only [stateGather,h,↓reduceIte,stateRuns,sumRangeFE2_eq,m2B_mul]
    rw [gather_sum _ _ _ _ _ _ _ (by decide) (by omega)]
    simp only [Nat.zero_add]
  · simp only [stateGather,h,↓reduceIte]

/-- For i in the low 7-bit cube, the ordering t = 17*i mod 128
    has inverse i = 113*t mod 128. For lane l the last l elements
    overflow into the next page. Only the last 16 spill weights are needed. -/
def messageGather (u v : Nat → FE2) (ctx : DotContext) (low : Array GatherFactor) : Nat → FE2 :=
  let base := streamBase/128
  let carries := Array.ofFn fun q : Fin 18 =>
    sumRangeFE2 16 fun t => m2B (v t) (ctx.page (base+q.val+17*t))
  let wt := fun t extra =>
    let i := 113*t%128
    m2B (u i) (carries.getD (17*i/128+extra) 0)
  let direct := prepareGather 128 fun t => wt t 0
  let spill := prepareGather 16 fun t => wt (112+t) 1
  fun l => if l < 17 then
    dotGFArr direct low 0 l (128-l) + dotGFArr spill low (16-l) 0 l
  else messageRuns u v ctx (streamBase+l)

private theorem message_reorder (f : Nat → FE2) :
    ∑ t ∈ range 128, f (113*t%128) = ∑ i ∈ range 128, f i := by
  refine sum_bij (fun t _ => 113*t%128) (fun _ _ => mem_range.mpr (by omega)) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb he
    have := mem_range.mp ha
    have := mem_range.mp hb
    have h1 : 17*(113*a%128)%128 = a := by omega
    have h2 : 17*(113*b%128)%128 = b := by omega
    omega
  · intro i hi
    have := mem_range.mp hi
    exact ⟨17*i%128,mem_range.mpr (by omega),by omega⟩

theorem messageGather_eq (u v : Nat → FE2) (ctx : DotContext) (l : Nat) :
    messageGather u v ctx (prepareGather 128 ctx.low) l = messageRuns u v ctx (streamBase+l) := by
  by_cases hl : l < 17
  · simp only [messageGather,hl,↓reduceIte,messageRuns]
    rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega),
      gather_sum _ _ _ _ _ _ _ (by omega) (by omega),sumRangeFE2_eq,← message_reorder]
    conv_rhs => arg 1; arg 1; rw [show 128 = (128-l)+l by omega]
    rw [sum_range_add]
    refine congrArg₂ (· + ·) (sum_congr rfl fun t ht => ?_) (sum_congr rfl fun t ht => ?_)
    · have h := mem_range.mp ht
      simp only [Nat.zero_add,Nat.add_zero,m2B_mul]
      let i := 113*t%128
      have hm : 17*i%128 = t := by unfold i; omega
      rw [show (streamBase+l+17*i)%128 = l+t by unfold streamBase; omega,
        show (streamBase+l+17*i)/128-streamBase/128 = 17*i/128 by unfold streamBase; omega]
      exact mul_right_comm _ _ _
    · have h := mem_range.mp ht
      simp only [Nat.zero_add,m2B_mul]
      rw [show 112+(16-l+t) = 128-l+t by omega]
      let i := 113*(128-l+t)%128
      have hm : 17*i%128 = 128-l+t := by unfold i; omega
      rw [show (streamBase+l+17*i)%128 = t by unfold streamBase; omega,
        show (streamBase+l+17*i)/128-streamBase/128 = 17*i/128+1 by unfold streamBase; omega]
      exact mul_right_comm _ _ _
  · simp only [messageGather,hl,↓reduceIte]

end Packed674.Unified.Terminal.Grid
