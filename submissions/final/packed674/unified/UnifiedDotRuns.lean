import UnifiedDotScalar

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

/-- For continuation lanes the first address ends in seven one bits.
    The two low-digit buckets are independent of lane number. -/
def continueRuns (u v : Nat → FE2) (ctx : DotContext) : Nat → FE2 :=
  let bucket := fun q => sumRangeFE2 128 fun i =>
    if (127+i)/128 = q then m2B (u i) (ctx.low ((127+i)%128)) else 0
  let c0 := bucket 0
  let c1 := bucket 1
  fun a =>
    let carry := fun q => sumRangeFE2 16 fun t => m2B (v t) (ctx.page (a/128+q+t))
    m2B c0 (carry 0) + m2B c1 (carry 1)

theorem continueRuns_eq (u v : Nat → FE2) (ctx : DotContext) (l : Nat) :
    continueRuns u v ctx (yAddr 0 l - 1) =
      strideCache u v ctx 1 ((yAddr 0 l - 1)/128) (yAddr 0 l - 1) := by
  let a := yAddr 0 l - 1
  have ha : a%128 = 127 := by unfold a yAddr states rows; omega
  simp only [continueRuns,strideCache,sumRangeFE2_eq,m2B_mul,one_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  have hx : (a+i)/128-a/128 < 1+1 := by omega
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hx,Option.getD_some]
  dsimp only
  rw [show (a+i)%128=(127+i)%128 by omega,show (a+i)/128-a/128=(127+i)/128 by omega]
  by_cases he : (127+i)/128=0
  · simp [he]
  · simp [show (127+i)/128=1 by omega]

def messageRuns (u v : Nat → FE2) (ctx : DotContext) : Nat → FE2 :=
  let base := streamBase/128
  let carries := Array.ofFn fun q : Fin 18 =>
    sumRangeFE2 16 fun t => m2B (v t) (ctx.page (base+q.val+17*t))
  fun a => sumRangeFE2 128 fun i =>
    let w := a+17*i
    m2B (m2B (u i) (ctx.low (w%128))) (carries.getD (w/128-base) 0)

theorem messageRuns_eq (u v : Nat → FE2) (ctx : DotContext) :
    messageRuns u v ctx = strideCache u v ctx 17 (streamBase/128) := by
  simp only [messageRuns,strideCache,m2B_mul]

def stateRuns (r lo : List FE2) (ctx : DotContext) : Nat → FE2 :=
  let low := lowPair id 7 r lo
  let tail := m2B (repeated r) (ctx.low 127)
  let rh := cacheEq (r.drop 7)
  fun l =>
    m2B low (sumRangeFE2 20 (fun j => m2B (rh j) (ctx.page (20*l+j)))) +
    m2B tail (ctx.page (20*l+19))

theorem stateRuns_eq (r lo : List FE2) (ctx : DotContext) :
    stateRuns r lo ctx = stateCache r lo ctx := by
  simp only [stateRuns,stateCache,m2B_mul]

def inputRuns (r lo hi : List FE2) (vs : Array FE2) (ctx : DotContext) : Nat → FE2 :=
  let u := cacheEq (r.take 7)
  let v := cacheEq (r.drop 7)
  let w := splitEq r
  let sig := sigCache w ctx
  let msg := messageRuns u v ctx
  let cont := continueRuns u v ctx
  let get := fun a => m2B (ctx.low a) (ctx.page (a/128))
  fun l =>
    let a := yAddr 0 l - 1
    cont a - m2B (w 0) (get a) +
      sumRangeFE2 4 (fun i => m2B (w (2048+i)) (get (a+(2048+i)))) +
      sumRangeFE2 31 (fun i => m2B (w (2452+i)) (get (a+(2452+i)))) +
      if l < 17 then
        msg (streamBase+l) +
          sumRangeFE2 4 (fun i => m2B (w (2048+i)) (readDot lo hi vs (messageRead (2048+i) l))) +
          sig l
      else 0

theorem inputRuns_eq (r lo hi : List FE2) (vs : Array FE2) (ctx : DotContext) :
    inputRuns r lo hi vs ctx = inputCache r lo hi vs ctx := by
  funext l
  simp only [inputRuns,inputCache,messageRuns_eq,continueRuns_eq,m2B_mul]

def dotRunsContext (lo hi : List FE2) (vs : Array FE2) : DotContext :=
  let high := cacheEq hi
  let pages := Array.ofFn fun i : Fin 8192 => m2B (high (i.val/128)) (vs.getD (i.val%128) 0)
  ⟨cacheEq lo, fun i => if h : i < 8192 then pages[i]'(by simp [pages,h]) else pageDot hi vs i⟩

theorem dotRunsContext_eq (lo hi : List FE2) (vs : Array FE2) :
    dotRunsContext lo hi vs = dotContext lo hi vs := by
  simp only [dotRunsContext,dotContext,m2B_mul]

end Packed674.Unified.Terminal.Grid
