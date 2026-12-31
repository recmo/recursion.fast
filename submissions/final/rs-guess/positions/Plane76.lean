import Typed76

namespace Trial.Entry.Capture
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674 Packed674.Unified.Terminal.Grid Tables Packed674.Unified.Terminal.Placement
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

-- The bit planes occupy 8192 K words at the top of the physical stack.
def planeStart := 2 * (127 * 8192)

def planeRows (r : Result) : Array (FE2 × (Nat → FE2)) :=
  let ry := r.core.wire.ry
  let points := powerRows (ry.take 14).toArray
  let hi := powerRows (Array.ofFn fun i : Fin 13 => eqAtFB (ry.drop 14) (32+i.val))
  let mu := r.core.μ
  Array.ofFn fun k : Fin 32 =>
    let scale := r.core.state.weights k * invFrobFE2 k.val (mu*mu)
    (m2B scale (planeWeight (hi.getD k.val #[])),
     (Bridge.lookup (points.getD k.val #[]).toList).read)

def planeTerms (r : Result) : List Bridge.Term :=
  let rows := planeRows r
  (List.range 16384).map fun i =>
    (planeStart+i, ∑ k : Fin 32,
      let a := rows[k.val]'(by simp [rows,planeRows])
      m2B a.1 (a.2 i))

def planes : Project := fun r eq => Bridge.fastProject eq (planeTerms r)

def planeFactor (r : Result) (k : Fin 32) (i : Nat) :=
  let ry := r.core.wire.ry
  r.core.state.weights k * invFrobFE2 k.val (r.core.μ*r.core.μ) *
    sumRangeFE2 128 (planePage k (ry.drop 14)) *
    eqAtFB ((ry.take 14).map (invFrobFE2 k.val)) i

theorem planeTerms_eq (r : Result) :
    planeTerms r = (List.range 16384).map fun i =>
      (planeStart+i, ∑ k : Fin 32, planeFactor r k i) := by
  simp only [planeTerms,planeRows,planeFactor,Array.getElem_ofFn,powerRows_eq,
    Array.map_ofFn,Function.comp_def,planeWeight_eq,Bridge.lookup_eq,
    Array.toList_map,m2B_mul]

theorem planes_eq (r : Result) (eq : Equation) :
    planes r eq = Bridge.project eq ((List.range 16384).map fun i =>
      (planeStart+i, ∑ k : Fin 32, planeFactor r k i)) := by
  rw [planes,Bridge.fastProject_eq,planeTerms_eq]

theorem plane_route {i : Nat} (hi : i < 16384) :
    Bridge.route ((planeStart+i)/4) = some (Bridge.slot (290746 + i/4)) := by
  unfold Bridge.route Bridge.rank planeStart
  split_ifs <;> try omega
  rw [Option.map_some, show 290746 + ((2 * (127 * 8192)+i)/4-520192) = 290746+i/4 by omega]

theorem stack_planes (z : Idx → E2) (r : Result) :
    BEEP.stackValue z (Bridge.placed (planeTerms r)) =
      ∑ i ∈ range 16384, (∑ k : Fin 32, (planeFactor r k i).toE2) *
        ofK2 (Bridge.unpack z (planeStart+i)) := by
  rw [Bridge.stack_eq,planeTerms_eq,List.map_map]
  simp only [Function.comp_def, toE2_sum]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

end Trial.Entry.Capture
