import UnifiedDotBank
import UnifiedDotGather

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

/-- The fixed-offset continuation suffix touches three pages. Its 35
    low-address products are independent of the requested lane. -/
def suffixGather (w : Nat → FE2) (ctx : DotContext) : Nat → FE2 :=
  let v0 := m2B (w 2048) (ctx.low 127)
  let v1 := sumRangeFE2 3 fun i => m2B (w (2049+i)) (ctx.low i)
  let v2 := sumRangeFE2 31 fun i => m2B (w (2452+i)) (ctx.low (19+i))
  fun a =>
    m2B v0 (ctx.page (a/128+16)) + m2B v1 (ctx.page (a/128+17)) + m2B v2 (ctx.page (a/128+20))

theorem suffixGather_eq (w : Nat → FE2) (ctx : DotContext) (l : Nat)
    (periodic : ∀ i, ctx.low i = ctx.low (i%128)) :
    let a := yAddr 0 l - 1
    let get := fun i => m2B (ctx.low i) (ctx.page (i/128))
    suffixGather w ctx a =
      sumRangeFE2 4 (fun i => m2B (w (2048+i)) (get (a+(2048+i)))) +
      sumRangeFE2 31 (fun i => m2B (w (2452+i)) (get (a+(2452+i)))) := by
  intro a get
  have ha : a%128 = 127 := by unfold a yAddr states rows; omega
  simp only [suffixGather,get,m2B_mul,sumRangeFE2_eq,sum_mul]
  conv_rhs => lhs; rw [show 4 = 3+1 by decide,sum_range_succ',add_comm]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (sum_congr rfl fun i hi => ?_))
    (sum_congr rfl fun i hi => ?_)
  · simp only [Nat.add_zero]
    rw [periodic (a+2048),show (a+2048)%128=127 by omega,
      show (a+2048)/128=a/128+16 by omega,mul_assoc]
  · have := mem_range.mp hi
    rw [show 2048+(i+1) = 2049+i by omega,periodic (a+(2049+i)),
      show (a+(2049+i))%128=i by omega,show (a+(2049+i))/128=a/128+17 by omega,mul_assoc]
  · have := mem_range.mp hi
    rw [periodic (a+(2452+i)),show (a+(2452+i))%128=19+i by omega,
      show (a+(2452+i))/128=a/128+20 by omega,mul_assoc]

structure Prepared where
  ctx : DotContext
  rows : Array GatherFactor
  digits : Array GatherFactor

def prepared (lo hi : List FE2) (vs : Array FE2) : Prepared :=
  let ctx := dotRunsContext lo hi vs
  ⟨ctx,prepareGather 3000 ctx.page,prepareGather 128 ctx.low⟩

def inputPrepared (r lo hi : List FE2) (vs : Array FE2) (g : Prepared) : Nat → FE2 :=
  let u := cacheEq (r.take 7)
  let v := cacheEq (r.drop 7)
  let w := splitEq r
  let sig := sigCache w g.ctx
  let msg := messageGather u v g.ctx g.digits
  let cont := continueRuns u v g.ctx
  let tails := suffixGather w g.ctx
  fun l =>
    let a := yAddr 0 l - 1
    cont a - m2B (w 0) (m2B (g.ctx.low a) (g.ctx.page (a/128))) + tails a +
      if l < 17 then
        msg l +
          sumRangeFE2 4 (fun i => m2B (w (2048+i)) (readDot lo hi vs (messageRead (2048+i) l))) +
          sig l
      else 0

theorem inputPrepared_eq (r lo hi : List FE2) (vs : Array FE2) (hlo : lo.length = 7) :
    inputPrepared r lo hi vs (prepared lo hi vs) = inputRuns r lo hi vs (dotRunsContext lo hi vs) := by
  have hp (i : Nat) : (dotRunsContext lo hi vs).low i = (dotRunsContext lo hi vs).low (i%128) := by
    simp only [dotRunsContext_eq,dotContext_eq,eqAtFB_eq]
    exact (by simpa only [hlo,show (2:Nat)^7 = 128 by decide] using eqAtF_mod lo i)
  funext l
  simp only [inputPrepared,inputRuns,prepared,messageGather_eq,suffixGather_eq _ _ _ hp,add_assoc]

def physicalPrepared (col : ColFn) (top : Bool) (claim : KClaimF) (k : Fin 32) : Prepared → Projection :=
  if claim.point.length = 15 then
    let r := coeffRow claim k
    fun ctx lo hi vs =>
      let state := stateGather r lo.tail ctx.ctx ctx.rows
      let eval := if top then state else
        let input := inputPrepared r lo.tail hi vs ctx
        fun l => if l < 25 then input l else state (l-25)
      let scale := scaleRuns col lo
      sumRangeFE2 150 fun l => m2B (scale l) (eval l)
  else fun _ => projectDot (physicalOpt inputOpt top claim k)

theorem physicalPrepared_eq (col : ColFn) (top : Bool) (claim : KClaimF) (k : Fin 32)
    (lo hi : List FE2) (vs : Array FE2) (hlo : lo.length = 8) :
    physicalPrepared col top claim k (prepared lo.tail hi vs) lo hi vs =
      bankPhysical col top claim k (dotRunsContext lo.tail hi vs) lo hi vs := by
  have h := inputPrepared_eq (coeffRow claim k) lo.tail hi vs (by simp [hlo])
  simp only [prepared] at h
  by_cases hc : claim.point.length = 15 <;>
    simp only [physicalPrepared,bankPhysical,hc,↓reduceIte,prepared,stateGather_eq,h]

def partPrepared (cols : Columns) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (k : Fin 32) :
    Prepared → Projection :=
  let b := physicalPrepared (cols k).1 false sp.1 k
  let t := physicalPrepared (cols k).2 true sp.2 k
  let a := invFrobFE2 k.val μ
  let c := invFrobFE2 k.val (μ * μ)
  let plane := planeDot o.ry k
  fun ctx lo hi vs => b ctx lo hi vs + a * t ctx lo hi vs + c * plane lo hi vs

theorem partPrepared_eq (cols : Columns) (sp : KClaimF × KClaimF) (o : Wire.FastResult)
    (μ : FE2) (k : Fin 32) (lo hi : List FE2) (vs : Array FE2) (hlo : lo.length = 8) :
    partPrepared cols sp o μ k (prepared lo.tail hi vs) lo hi vs =
      partBank cols sp o μ k (dotRunsContext lo.tail hi vs) lo hi vs := by
  simp only [partPrepared,partBank,physicalPrepared_eq _ _ _ _ lo hi vs hlo]

def dotPrepared (_x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (_ts : List FE2) (ds : List Digest) (cols : Columns) : Dot7 :=
  let out := ringOutB1F ds
  let cache := Array.ofFn fun k : Fin 32 =>
    (out.1.1.getD (k.val/8) 0 * out.1.2.getD (k.val%8) 0, partPrepared cols sp o μ k)
  fun lo hi _ vs =>
    let ctx := prepared lo.tail hi vs
    scalarCache o ctx.ctx lo + out.2 * (∑ i : Fin 4, ∑ j : Fin 8,
      let term := cache[8*i.val+j.val]'(by simp only [cache,Array.size_ofFn]; omega)
      term.1 * term.2 ctx lo hi vs)

theorem dotPrepared_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    dotPrepared x sp o μ ts ds (bank sp) lo hi vs.toList vs =
      dot7 (claimOfBHF (bundleBank sp o μ ts (bank sp)) [scalarOpt x o] (ringOutB1F ds)).f lo hi vs.toList := by
  rw [← dotBank_eq x sp o μ ts ds lo hi vs hlo hhi]
  have hctx : (prepared lo.tail hi vs).ctx = dotRunsContext lo.tail hi vs := rfl
  simp only [dotPrepared,dotBank,Array.getElem_ofFn,partPrepared_eq _ _ _ _ _ lo hi vs hlo,hctx]

end Packed674.Unified.Terminal.Grid
