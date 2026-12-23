import UnifiedOptimized
import PackedClaim
import Subfield32TwinVTwBFast

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

abbrev Projection := List FE2 → List FE2 → Array FE2 → FE2

def projectDot (f : List FE2 → FE2) : Projection :=
  fun lo hi vs => sumRangeFE2 128 fun j =>
    f (lo ++ cubePtF 7 j ++ hi) * vs.getD j 0

theorem projectDot_eq (f : List FE2 → FE2) (lo hi : List FE2) (vs : Array FE2) :
    projectDot f lo hi vs = dot7 f lo hi vs.toList := by
  simp only [projectDot,sumRangeFE2_eq,dot7,sumR_eq_sum',Array.getD_eq_getD_getElem?,
    List.getD_eq_getElem?_getD,Array.getElem?_toList]

theorem dot7_add (a b : List FE2 → FE2) (lo hi s : List FE2) :
    dot7 (fun x => a x + b x) lo hi s = dot7 a lo hi s + dot7 b lo hi s := by
  simp only [dot7,sumR_eq_sum',add_mul,sum_add_distrib]

theorem dot7_scale (t : FE2) (a : List FE2 → FE2) (lo hi s : List FE2) :
    dot7 (fun x => t * a x) lo hi s = t * dot7 a lo hi s := by
  simp only [dot7,sumR_eq_sum',mul_sum,mul_assoc]

private theorem pair_at (a b : FClaim) (r : FE2) (pt : List FE2) :
    (batchF r [a,b]).f pt = a.f pt + r * b.f pt := by
  change 0 + 1 * a.f pt + (1 * r) * b.f pt = _
  rw [zero_add,one_mul,one_mul]

private theorem ring_dot (fb : FrobBundleF32) (f g lo hi s : List FE2) :
    dot7 (frobCombineF fb f g).f lo hi s =
      ∑ i : Fin 4, ∑ j : Fin 8, f.getD i.val 0 * g.getD j.val 0 *
        dot7 (fb.claims ⟨8*i.val+j.val, by omega⟩).f lo hi s := by
  simp only [dot7,sumR_eq_sum',frobCombineF,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

/-- Construct the 32 conjugate projections once, outside both the seven-bit
    cube and the four projection twists. Each closure can retain its own
    transformed point and lane table, independent of the evaluation point. -/
def batchDot (scalar : Projection) (parts : Fin 32 → Projection)
    (out : (List FE2 × List FE2) × FE2) : Dot7 :=
  let cache := Array.ofFn fun k : Fin 32 =>
    (out.1.1.getD (k.val/8) 0 * out.1.2.getD (k.val%8) 0, parts k)
  fun lo hi _ vs =>
    scalar lo hi vs + out.2 * (∑ i : Fin 4, ∑ j : Fin 8,
      let term := cache[8*i.val+j.val]'(by simp only [cache,Array.size_ofFn]; omega)
      term.1 * term.2 lo hi vs)

theorem batchDot_eq (sc : FClaim) (fb : FrobBundleF32)
    (out : (List FE2 × List FE2) × FE2)
    (scalar : Projection) (parts : Fin 32 → Projection)
    (lo hi : List FE2) (vs : Array FE2)
    (hs : scalar lo hi vs = dot7 sc.f lo hi vs.toList)
    (hp : ∀ k, parts k lo hi vs = dot7 (fb.claims k).f lo hi vs.toList) :
    batchDot scalar parts out lo hi vs.toList vs =
      dot7 (claimOfBHF fb [sc] out).f lo hi vs.toList := by
  have pair : (claimOfBHF fb [sc] out).f =
      fun x => sc.f x + out.2 * (frobCombineF fb out.1.1 out.1.2).f x := by
    funext x
    exact pair_at _ _ _ _
  rw [pair,dot7_add,dot7_scale,ring_dot]
  simp only [batchDot,Array.getElem_ofFn,hs,hp]
  refine congrArg (_ + ·) (congrArg (_ * ·) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_))
  rw [show (8*i.val+j.val)/8 = i.val by omega,show (8*i.val+j.val)%8 = j.val by omega]

def dotOpt (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) : Dot7 :=
  let fb := bundleOpt sp o μ ts
  batchDot (projectDot (scalarOpt x o).f) (fun k => projectDot (fb.claims k).f) (ringOutB1F ds)

theorem dotOpt_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (lo hi : List FE2) (vs : Array FE2)
    (_hlo : lo.length = 8) (_hhi : hi.length = 6) :
    dotOpt x sp o μ ts ds lo hi vs.toList vs =
      dot7 (claimOfBHF (bundleOpt sp o μ ts) [scalarOpt x o] (ringOutB1F ds)).f lo hi vs.toList :=
  batchDot_eq (scalarOpt x o) (bundleOpt sp o μ ts) (ringOutB1F ds)
    (projectDot (scalarOpt x o).f)
    (fun k => projectDot ((bundleOpt sp o μ ts).claims k).f)
    lo hi vs (projectDot_eq _ lo hi vs) (fun _ => projectDot_eq _ lo hi vs)

end Packed674.Unified.Terminal.Grid
