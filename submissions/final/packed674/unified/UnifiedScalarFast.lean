import UnifiedWireFast

namespace Packed674.Unified.Terminal.Grid
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm6.Tower32 Placement
open LeanVM.Parameters LeanVM.Protocol.Compile Finset
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def typedF (r p : List FE2) : FE2 :=
  ∑ y ∈ range (2^21), eqAtF r y * (address y).elim 0 (fun i => eqAtF p i)

theorem typedF_dec (r : List FE2) (p : List E2) :
    FE2.toE2 (typedF r (p.map FE2.ofE2)) = typedWeight (2^21) (r.map FE2.toE2) p := by
  rw [typedF, ← coe_tE, map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [coe_tE, toE2_mul', toE2_eqAtF, tapWeight]
  cases address y <;> simp only [Option.elim, toE2_zero', toE2_eqAtF, map_toE2_ofE2]

def knownF (x : Hdr) (r : List FE2) : FE2 :=
  ∑ y ∈ range (2^21), eqAtF r y * algebraMap K FE2 (known (publicWords x) y)

theorem knownF_dec (x : Hdr) (r : List FE2) :
    FE2.toE2 (knownF x r) = atPoint (2^21) (r.map FE2.toE2) (known (publicWords x)) := by
  rw [knownF, ← coe_tE, map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [coe_tE, toE2_mul', toE2_eqAtF, toE2_algebraMap]

def scalarF (x : Hdr) (o : Wire.FastResult) : FClaim :=
  if o.coeff = 0 then ⟨fun _ => 0, o.value⟩
  else liftTowerF ⟨typedF o.ry, o.value / o.coeff - knownF x o.ry - o.wEval⟩

theorem scalarF_dec (x : Hdr) (o : Wire.FastResult) :
    (scalarF x o).dec = scalar x o.decode := by
  unfold scalarF scalar Wire.FastResult.decode
  have hz : o.coeff.toE2 = 0 ↔ o.coeff = 0 := by rw [← toE2_zero', FE2.toE2_injective.eq_iff]
  simp only [hz]
  split
  · exact Prod.ext (funext fun _ => toE2_zero') rfl
  · rw [liftTowerF_dec]
    unfold Batch.scalar typedClaim
    apply congrArg liftTower
    simp only [FClaim.dec, typedF_dec, toE2_sub', FE2.toE2_div, knownF_dec]

end Packed674.Unified.Terminal.Grid
