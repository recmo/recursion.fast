import SparseTables
import SparseBank

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

namespace Tables

/-- Generate the 32 conjugates once before evaluating the four twisted points. -/
def cachedBuild (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ds : List Digest) (cols : Columns) : Ready :=
  let out := ringOutB1F ds
  let bottom := powerRows sp.1.point.toArray
  let top := powerRows sp.2.point.toArray
  let points := powerRows (o.ry.take 14).toArray
  let weights := powerRows (Array.ofFn fun i : Fin 64 =>
    eqAtFB ((o.ry.take 14).drop 8) i.val)
  let cache := Array.ofFn fun k : Fin 32 =>
    let f := invFrobFE2 k.val
    let row : Part := ⟨cols k, (bottom.getD k.val #[]).toList.take 12,
      (top.getD k.val #[]).toList.take 12, f μ, f (μ*μ),
      sumRangeFE2 128 (planePage k (o.ry.drop 14)), (points.getD k.val #[]).toList,
      weights.getD k.val #[]⟩
    (out.1.1.getD (k.val/8) 0 * out.1.2.getD (k.val%8) 0, row)
  ⟨out.2,cache,Array.size_ofFn ..⟩

theorem cachedBuild_eq (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ds : List Digest) (cols : Columns) :
    cachedBuild sp o μ ds cols = build sp o μ ds cols := by
  simp only [cachedBuild,build,makePart,powerRows_eq,Array.toList_map,
    coeffRow,Array.map_ofFn,Function.comp_def]

def cachedDot (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (cols : Columns) : Built Dot7 :=
  if sp.1.point.length = 15 ∧ sp.2.point.length = 15 then
    launch o (cachedBuild sp o μ ds cols)
  else ⟨dotBasis x sp o μ ts ds cols⟩

theorem cachedDot_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (cols : Columns) :
    cachedDot x sp o μ ts ds cols = dotBuilt x sp o μ ts ds cols := by
  simp only [cachedDot,dotBuilt,cachedBuild_eq]

end Tables
end Packed674.Unified.Terminal.Grid
