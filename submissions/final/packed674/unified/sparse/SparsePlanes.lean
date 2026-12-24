import SparseComponents

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def planePages (r : List FE2) (k : Fin 32) : Pages → List FE2 → FE2 :=
  let fixed := sumRangeFE2 128 (planePage k (r.drop 14))
  let f := invFrobFE2 k.val
  let rl := r.take 14
  let weights := Array.ofFn fun i : Fin 64 => f (eqAtFB (rl.drop 8) i.val)
  fun p lo => m2B (m2B (lowPair f 8 rl lo) fixed)
    (sumRangeFE2 64 (fun i => m2B (weights.getD i 0) (p (8128+i))))

private theorem factor (a b : FE2) (w : Array FE2) (hi : List FE2) (vs : Array FE2) :
    a * b * sumRangeFE2 64 (fun i => w.getD i 0 * pageDot hi vs (8128+i)) =
    a * eqAtFB hi 63 * b * sumRangeFE2 64 (fun i => w.getD i 0 * vs.getD (i+64) 0) := by
  simp only [sumRangeFE2_eq,mul_sum]
  refine sum_congr rfl fun i hi' => ?_
  have h := mem_range.mp hi'
  rw [pageDot,show (8128+i)/128=63 by omega,show (8128+i)%128=i+64 by omega]
  ac_rfl

theorem planePages_eq (r : List FE2) (k : Fin 32) (lo hi : List FE2) (vs : Array FE2) :
    planePages r k (pageDot hi vs) lo = planeDot r k lo hi vs := by
  simp only [planePages,planeDot,m2B_mul]
  exact factor _ _ _ _ _

theorem Fuses.plane (r : List FE2) (k : Fin 32) (lo : List FE2) :
    Fuses (fun p => planePages r k p lo) := by
  intro rows
  simp only [planePages,m2B_mul,sumRangeFE2_eq,mul_sum]
  exact sum_comm

def partPages (cols : Columns) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (k : Fin 32) : Prepared → List FE2 → FE2 :=
  let b := physicalPages (cols k).1 false sp.1 k
  let t := physicalPages (cols k).2 true sp.2 k
  let a := invFrobFE2 k.val μ
  let c := invFrobFE2 k.val (μ * μ)
  let plane := planePages o.ry k
  fun ctx lo => b ctx lo + a * t ctx lo + c * plane ctx.ctx.page lo

theorem partPages_eq (cols : Columns) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (k : Fin 32) (lo hi : List FE2) (vs : Array FE2)
    (hb : sp.1.point.length = 15) (ht : sp.2.point.length = 15) :
    partPages cols sp o μ k (prepared lo.tail hi vs) lo =
      partPrepared cols sp o μ k (prepared lo.tail hi vs) lo hi vs := by
  have hp : (prepared lo.tail hi vs).ctx.page = pageDot hi vs := by
    simp only [prepared,dotRunsContext_eq,dotContext_eq]
  simp only [partPages,partPrepared,physicalPages_eq _ _ _ _ _ _ _ hb,
    physicalPages_eq _ _ _ _ _ _ _ ht,hp,planePages_eq]

theorem Fuses.part (cols : Columns) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (k : Fin 32) (lo : List FE2) (low : Pages) :
    Fuses (fun p => partPages cols sp o μ k (prepPages ⟨low,p⟩) lo) := by
  simp only [partPages]
  exact add (add (physical _ _ _ _ _ _) (scale _ (physical _ _ _ _ _ _))) (scale _ (plane _ _ _))

end Packed674.Unified.Terminal.Grid
