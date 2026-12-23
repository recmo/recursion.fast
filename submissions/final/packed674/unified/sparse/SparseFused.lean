import SparsePrepared

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

theorem Fuses.byPages (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ds : List Digest) (cols : Columns) (lo : List FE2) (low : Pages) :
    Fuses (fun p => Grid.byPages sp o μ ds cols ⟨low,p⟩ lo) := by
  intro rows
  simp only [Grid.byPages,Array.getElem_ofFn]
  have h := scalar o lo low rows
  dsimp only at h
  rw [h,sum_add_distrib,← mul_sum]
  refine congrArg (_ + ·) (congrArg (_ * ·) ?_)
  rw [sum_comm (s := range 64)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := range 64)]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  exact congrArg (_ * ·) (part cols sp o μ ⟨8*i.val+j.val,by omega⟩ lo low rows)

/-- Fuse the 64 basis evaluations using one remapped page table for
    every component. Keep the basis formula for unshaped sponge claims. -/
def dotFused (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (cols : Columns) : Dot7 :=
  if sp.1.point.length = 15 ∧ sp.2.point.length = 15 then
    let eval := byPages sp o μ ds cols
    fun lo hi _ vs => eval (sparseContext lo.tail hi vs) lo
  else dotBasis x sp o μ ts ds cols

theorem dotFused_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    dotFused x sp o μ ts ds (bank sp) lo hi vs.toList vs =
      dot7 (reindex (claimOfBHF (bundleBank sp o μ ts (bank sp)) [scalarOpt x o] (ringOutB1F ds)).f)
        lo hi vs.toList := by
  rw [← dotBasis_eq x sp o μ ts ds lo hi vs hlo hhi,dotFused]
  split
  next h =>
    let rows := fun q => pageDot (bitsF q 6) (sparseRow hi vs q)
    have hp : sparsePage hi vs = fun j => ∑ q ∈ range 64, rows q j := funext (sparsePage_eq hi vs)
    simp only [sparseContext_eq,hp,dotBasis,sumRangeFE2_eq]
    exact (Fuses.byPages sp o μ ds (bank sp) lo (eqAtFB lo.tail) rows).trans
      (sum_congr rfl fun q _ => byPages_eq x sp o μ ts ds (bank sp) lo (bitsF q 6)
        (sparseRow hi vs q) h.1 h.2)
  · rfl

end Packed674.Unified.Terminal.Grid
