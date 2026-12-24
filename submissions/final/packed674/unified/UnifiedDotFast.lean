import UnifiedDotInput
import UnifiedDotPlane

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000


def physicalDot (top : Bool) (claim : KClaimF) (k : Fin 32) : Projection :=
  if claim.point.length = 15 then
    let r := coeffRow claim k
    let col := coeffCol claim k
    fun lo hi vs =>
      let state := stateDot r lo.tail hi vs
      let eval := if top then state else
        let input := inputDot r lo.tail hi vs
        fun l => if l < 25 then input l else state (l-25)
      sumRangeFE2 150 fun l => laneScale col lo l * eval l
  else projectDot (physicalOpt inputOpt top claim k)

private theorem lane_dot (top : Bool) (r lo hi : List FE2) (vs : Array FE2) (l : Nat)
    (hr : 7 ≤ r.length) (hlo : lo.length = 7) :
    (if top then stateDot r lo hi vs l else if l < 25 then inputDot r lo hi vs l else
      stateDot r lo hi vs (l-25)) =
      dot7 (fun p => laneFn inputOpt top r p l) lo hi vs.toList := by
  cases top
  · by_cases hl : l < 25
    · simp only [laneFn,Bool.false_eq_true,↓reduceIte,hl,inputDot_eq _ _ _ _ _ hr hlo]
    · simp only [laneFn,Bool.false_eq_true,↓reduceIte,hl]
      exact stateDot_eq _ _ _ _ _ hlo
  · exact stateDot_eq _ _ _ _ _ hlo

private theorem pieces (lo hi : List FE2) (j : Nat) (hlo : lo.length = 8) (hhi : hi.length = 6) :
    (lo ++ cubePtF 7 j ++ hi).take 1 = lo.take 1 ∧
    ((lo ++ cubePtF 7 j ++ hi).take 21).drop 1 = lo.tail ++ cubePtF 7 j ++ hi := by
  rw [List.take_of_length_le (show (lo ++ cubePtF 7 j ++ hi).length ≤ 21 by
    simp [cubePtF,hlo,hhi])]
  cases lo with
  | nil => simp at hlo
  | cons _ _ => exact ⟨rfl,rfl⟩

theorem physicalDot_eq (top : Bool) (claim : KClaimF) (k : Fin 32) (lo hi : List FE2)
    (vs : Array FE2) (hlo : lo.length = 8) (hhi : hi.length = 6) :
    physicalDot top claim k lo hi vs =
      dot7 (physicalOpt inputOpt top claim k) lo hi vs.toList := by
  by_cases hc : claim.point.length = 15
  · have hr := coeffRow_length claim k hc
    have hl : lo.tail.length = 7 := by simp [hlo]
    simp only [physicalDot,physicalOpt,hc,↓reduceIte,sumRangeFE2_eq,dot7,sumR_eq_sum',sum_mul]
    rw [sum_comm (s := range 128)]
    refine sum_congr rfl fun l _ => ?_
    have h := lane_dot top (coeffRow claim k) lo.tail hi vs l (by omega) hl
    rw [ite_apply]
    rw [h,dot7,sumR_eq_sum',mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [laneScale,(pieces lo hi j hlo hhi).1,(pieces lo hi j hlo hhi).2,mul_assoc]
  · rw [physicalDot,ite_eq_right hc,projectDot_eq]

def partDot (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (k : Fin 32) : Projection :=
  let b := physicalDot false sp.1 k
  let t := physicalDot true sp.2 k
  let a := invFrobFE2 k.val μ
  let c := invFrobFE2 k.val (μ * μ)
  let plane := planeDot o.ry k
  fun lo hi vs => b lo hi vs + a * t lo hi vs + c * plane lo hi vs

theorem partDot_eq (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (ts : List FE2)
    (k : Fin 32) (lo hi : List FE2) (vs : Array FE2) (hlo : lo.length = 8) (hhi : hi.length = 6) :
    partDot sp o μ k lo hi vs = dot7 ((bundleOpt sp o μ ts).claims k).f lo hi vs.toList := by
  simp only [partDot,bundleOpt,dot7_add,dot7_scale,physicalDot_eq _ _ _ _ _ _ hlo hhi,planeDot_eq _ _ _ _ _ hlo]

def dotFast (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (_ts : List FE2) (ds : List Digest) : Dot7 :=
  batchDot (projectDot (scalarOpt x o).f) (partDot sp o μ) (ringOutB1F ds)

theorem dotFast_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    dotFast x sp o μ ts ds lo hi vs.toList vs =
      dot7 (claimOfBHF (bundleOpt sp o μ ts) [scalarOpt x o] (ringOutB1F ds)).f lo hi vs.toList :=
  batchDot_eq (scalarOpt x o) (bundleOpt sp o μ ts) (ringOutB1F ds)
    (projectDot (scalarOpt x o).f) (partDot sp o μ)
    lo hi vs (projectDot_eq _ lo hi vs) (fun k => partDot_eq sp o μ ts k lo hi vs hlo hhi)

end Packed674.Unified.Terminal.Grid
