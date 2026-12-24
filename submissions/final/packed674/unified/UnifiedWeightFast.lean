import UnifiedScalarFast
import Lvm6VTwBSp

namespace Packed674.Unified.Terminal.Placement
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm6.Tower32 Lvm6.KBB Lvm6.Ring32 Lvm6.Ring
open LeanVM.Parameters LeanVM.Protocol.Compile Finset
open LeanVM.Protocol.KeccakGkr (inState)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def Read.weightF (c : Nat) (p : List FE2) : Read → FE2
  | .tap i => eqPtF (bitsF (2*i+c) 21) p
  | .const _ => 0
  | .add a b => a.weightF c p + b.weightF c p

theorem Read.weightF_dec (r : Read) (c : Nat) (p : List E2) :
    (r.weightF c (p.map FE2.ofE2)).toE2 = r.weight c p := by
  induction r with
  | tap i =>
    rw [weightF, weight, toE2_eqPtF, map_toE2_ofE2]
    simpa only [← coe_tE] using congrArg (fun a => eqPt a p) (map_bitsF tE (2*i+c) 21)
  | const _ => exact toE2_zero'
  | add a b ha hb => rw [weightF, weight, toE2_add', ha, hb]

def physicalF (top : Bool) (claim : KClaimF) (k : Fin 32) (p : List FE2) :=
  ∑ i : Fin (2^21), spFrobWtBF 0 claim k (bitsF i.val 21) *
    (readAt top (i.val/2)).weightF (i.val%2) p

theorem physicalF_dec (top : Bool) (claim : KClaimF) (k : Fin 32) (p : List E2) :
    (physicalF top claim k (p.map FE2.ofE2)).toE2 = physicalWeight top claim.dec k p := by
  rw [physicalF, ← coe_tE, map_sum]
  unfold physicalWeight transpose
  refine sum_congr rfl fun i _ => ?_
  have h : (boolPt 21 i).map FE2.ofE2 = bitsF i.val 21 := by
    rw [Ty.boolPt_eq_bitsF, ← show (bitsF i.val 21 : List FE2).map FE2.toE2 = bitsF i.val 21 from by
      simpa only [← coe_tE] using map_bitsF tE i.val 21]
    simp [List.map_map, Function.comp_def, FE2.ofE2_toE2]
  rw [coe_tE, toE2_mul', Read.weightF_dec, ← h, toE2_spFrobWtBF]
  rfl

def planeTermF (y : Nat) (r : List FE2) (k : Fin 32) (p : List FE2) : FE2 :=
  if h : isBit y then
    let j : Fin 32 := ⟨y/page-32, by have := (bit_range h).1; omega⟩
    invFrobFE2 k.val (eqAtF r y) * tau32FE2 j * eqAtF p (2*bitBase+y%page)
  else 0

def planeF (r : List FE2) (k : Fin 32) (p : List FE2) :=
  ∑ y ∈ range (2^21), planeTermF y r k p

theorem planeF_dec (r : List FE2) (k : Fin 32) (p : List E2) :
    (planeF r k (p.map FE2.ofE2)).toE2 = planeWeight (2^21) (r.map FE2.toE2) k p := by
  rw [planeF, ← coe_tE, map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [coe_tE, planeTermF, planeTerm]
  split <;> simp only [toE2_mul', toE2_invFrobFE2, toE2_eqAtF, toE2_tau32FE2,
    map_toE2_ofE2, toE2_zero']

def paddingF (top : Bool) (claim : KClaimF) : FE2 :=
  claimSumB (if top then topStateOf 12 (column (fun _ => 0)) (output (fun _ => 0))
    else statesOfB (inState 12 (column (fun _ => 0))) 4) 12 claim.point claim.weights.toList

theorem paddingF_dec (top : Bool) (claim : KClaimF) :
    (paddingF top claim).toE2 = spongeValue top claim.dec (fun _ => 0) := by
  unfold paddingF spongeValue claimSumB
  rw [← coe_tE, map_sum]
  refine sum_congr rfl fun z _ => ?_
  split
  · rw [map_mul, map_sum, coe_tE, toE2_eqAtF]
    refine congrArg (_ * ·) (sum_congr rfl fun j _ => ?_)
    rw [toE2_mul', toE2_getD]
    simp only [KClaimF.dec, bitF, apply_ite FE2.toE2, toE2_one', toE2_zero']
  · exact map_zero tE

end Packed674.Unified.Terminal.Placement
