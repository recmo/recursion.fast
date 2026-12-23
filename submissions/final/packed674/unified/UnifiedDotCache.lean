import UnifiedDotFast

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

/-- Cache small Boolean equality tables. Preserve the usual cyclic indexing
    and avoid allocating exponentially large tables on malformed inputs. -/
def cacheEq (p : List FE2) : Nat → FE2 :=
  if p.length ≤ 7 then
    let a := eqKernelAFB p
    let n := 2^p.length
    fun i => a.getD (i%n) 0
  else eqAtFB p

theorem cacheEq_eq (p : List FE2) : cacheEq p = eqAtFB p := by
  funext i
  rw [cacheEq]
  split
  · dsimp only
    rw [eqKernelAFB_eq,eqKernelAF_getD,ite_eq_left (Nat.mod_lt _ (by positivity)),
      eqAtFB_eq,← eqAtF_mod]
  · rfl

def splitEq (p : List FE2) : Nat → FE2 :=
  let u := cacheEq (p.take 7)
  let v := cacheEq (p.drop 7)
  let n := 2^(p.take 7).length
  fun i => u i * v (i/n)

theorem splitEq_eq (p : List FE2) : splitEq p = eqAtFB p := by
  funext i
  simp only [splitEq,cacheEq_eq,eqAtFB_eq,← eqAtF_append,List.take_append_drop]

structure DotContext where
  low : Nat → FE2
  page : Nat → FE2

/-- All 32 conjugates and both sponge endpoints address the same 8192 pages. -/
def dotContext (lo hi : List FE2) (vs : Array FE2) : DotContext :=
  let high := cacheEq hi
  let pages := Array.ofFn fun i : Fin 8192 => high (i.val/128) * vs.getD (i.val%128) 0
  ⟨cacheEq lo, fun i => if h : i < 8192 then pages[i]'(by simp [pages,h]) else pageDot hi vs i⟩

theorem dotContext_eq (lo hi : List FE2) (vs : Array FE2) :
    dotContext lo hi vs = ⟨eqAtFB lo,pageDot hi vs⟩ := by
  simp only [dotContext,cacheEq_eq,Array.getElem_ofFn]
  congr 1
  funext i
  split <;> rfl

def stateCache (r lo : List FE2) (ctx : DotContext) : Nat → FE2 :=
  let low := lowPair id 7 r lo
  let tail := repeated r * ctx.low 127
  let rh := cacheEq (r.drop 7)
  fun l =>
    low * sumRangeFE2 20 (fun j => rh j * ctx.page (20*l+j)) +
    tail * ctx.page (20*l+19)

theorem stateCache_eq (r lo hi : List FE2) (vs : Array FE2) :
    stateCache r lo (dotContext lo hi vs) = stateDot r lo hi vs := by
  simp only [stateCache,dotContext_eq,cacheEq_eq,stateDot]

def strideCache (u v : Nat → FE2) (ctx : DotContext) (step base : Nat) : Nat → FE2 :=
  let carries := Array.ofFn fun q : Fin (step+1) =>
    sumRangeFE2 16 fun t => v t * ctx.page (base+q.val+step*t)
  fun a => sumRangeFE2 128 fun i =>
    let w := a+step*i
    u i * ctx.low (w%128) * carries.getD (w/128-base) 0

theorem strideCache_eq (r lo hi : List FE2) (vs : Array FE2) (a step : Nat) :
    strideCache (cacheEq (r.take 7)) (cacheEq (r.drop 7)) (dotContext lo hi vs) step (a/128) a =
      strideDot r lo hi vs a step := by
  simp only [strideCache,cacheEq_eq,dotContext_eq,strideDot]

def sigCache (w : Nat → FE2) (ctx : DotContext) : Nat → FE2 :=
  let cache := Array.ofFn fun q : Fin 4 =>
    sumRangeFE2 449 fun i => if (60+i)/128 = q.val then
      w (2052+i) * ctx.low ((60+i)%128) else 0
  fun l => ∑ q : Fin 4, cache[q.val]'(by simp [cache]) * ctx.page (7936+4*l+q.val)

theorem sigCache_eq (r lo hi : List FE2) (vs : Array FE2) :
    sigCache (splitEq r) (dotContext lo hi vs) = sigDot r lo hi vs := by
  simp only [sigCache,splitEq_eq,dotContext_eq,sigDot]

def inputCache (r lo hi : List FE2) (vs : Array FE2) (ctx : DotContext) : Nat → FE2 :=
  let u := cacheEq (r.take 7)
  let v := cacheEq (r.drop 7)
  let w := splitEq r
  let sig := sigCache w ctx
  let msg := strideCache u v ctx 17 (streamBase/128)
  let get := fun a => ctx.low a * ctx.page (a/128)
  fun l =>
    let a := yAddr 0 l - 1
    strideCache u v ctx 1 (a/128) a - w 0 * get a +
      sumRangeFE2 4 (fun i => w (2048+i) * get (a+(2048+i))) +
      sumRangeFE2 31 (fun i => w (2452+i) * get (a+(2452+i))) +
      if l < 17 then
        msg (streamBase+l) +
          sumRangeFE2 4 (fun i => w (2048+i) * readDot lo hi vs (messageRead (2048+i) l)) +
          sig l
      else 0

theorem inputCache_eq (r lo hi : List FE2) (vs : Array FE2) :
    inputCache r lo hi vs (dotContext lo hi vs) = inputDot r lo hi vs := by
  funext l
  by_cases hl : l < 17
  · have hb : (streamBase+l)/128 = streamBase/128 := by unfold streamBase; omega
    simp only [inputCache,inputDot,hl,↓reduceIte,strideCache,cacheEq_eq,dotContext_eq,
      strideDot,hb,splitEq_eq,gather,sigCache,sigDot]
  · simp only [inputCache,inputDot,hl,↓reduceIte,strideCache,cacheEq_eq,dotContext_eq,
      strideDot,splitEq_eq,gather]

def physicalCache (top : Bool) (claim : KClaimF) (k : Fin 32) : DotContext → Projection :=
  if claim.point.length = 15 then
    let r := coeffRow claim k
    let col := coeffCol claim k
    fun ctx lo hi vs =>
      let state := stateCache r lo.tail ctx
      let eval := if top then state else
        let input := inputCache r lo.tail hi vs ctx
        fun l => if l < 25 then input l else state (l-25)
      sumRangeFE2 150 fun l => laneScale col lo l * eval l
  else fun _ => projectDot (physicalOpt inputOpt top claim k)

theorem physicalCache_eq (top : Bool) (c : KClaimF) (k : Fin 32) (lo hi : List FE2) (vs : Array FE2) :
    physicalCache top c k (dotContext lo.tail hi vs) lo hi vs = physicalDot top c k lo hi vs := by
  by_cases h : c.point.length = 15 <;>
    simp only [physicalCache,physicalDot,h,↓reduceIte,stateCache_eq,inputCache_eq]

def partCache (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (k : Fin 32) :
    DotContext → Projection :=
  let b := physicalCache false sp.1 k
  let t := physicalCache true sp.2 k
  let a := invFrobFE2 k.val μ
  let c := invFrobFE2 k.val (μ * μ)
  let plane := planeDot o.ry k
  fun ctx lo hi vs => b ctx lo hi vs + a * t ctx lo hi vs + c * plane lo hi vs

theorem partCache_eq (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (k : Fin 32)
    (lo hi : List FE2) (vs : Array FE2) :
    partCache sp o μ k (dotContext lo.tail hi vs) lo hi vs = partDot sp o μ k lo hi vs := by
  simp only [partCache,partDot,physicalCache_eq]

def dotCached (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (_ts : List FE2) (ds : List Digest) : Dot7 :=
  let scalar := projectDot (scalarOpt x o).f
  let out := ringOutB1F ds
  let cache := Array.ofFn fun k : Fin 32 =>
    (out.1.1.getD (k.val/8) 0 * out.1.2.getD (k.val%8) 0, partCache sp o μ k)
  fun lo hi _ vs =>
    let ctx := dotContext lo.tail hi vs
    scalar lo hi vs + out.2 * (∑ i : Fin 4, ∑ j : Fin 8,
      let term := cache[8*i.val+j.val]'(by simp only [cache,Array.size_ofFn]; omega)
      term.1 * term.2 ctx lo hi vs)

theorem dotCached_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    dotCached x sp o μ ts ds lo hi vs.toList vs =
      dot7 (claimOfBHF (bundleOpt sp o μ ts) [scalarOpt x o] (ringOutB1F ds)).f lo hi vs.toList := by
  rw [← dotFast_eq x sp o μ ts ds lo hi vs hlo hhi]
  simp only [dotCached,dotFast,batchDot,Array.getElem_ofFn,partCache_eq]

end Packed674.Unified.Terminal.Grid
