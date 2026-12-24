import UnifiedLanes

namespace Packed674.Unified.Terminal.Placement
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm6.Tower32 Finset
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000

/-- 2,560 physical rows occupy five aligned blocks of 512. The 1,152
    additional active rows all read the last physical permutation. -/
def blocks (r p : List FE2) (l : Nat) :=
  lowPair id 9 r p * sumRangeFE2 5 (fun j =>
    eqAtFB (r.drop 9) j * eqAtFB (p.drop 9) (j+5*l))

theorem blocks_eq (r p : List FE2) (l : Nat) :
    blocks r p l = ∑ x ∈ range 2560, eqAtF r x * eqAtF p (l*rows+x) := by
  rw [blocks, sumRangeFE2_eq, mul_sum, show 2560 = 2^9*5 by decide, sum_range_mulW]
  refine sum_congr rfl fun j _ => ?_
  have e := lowPair_eq id (fun _ _ => rfl) 9 j (j+5*l) r p
  simp only [id_eq] at e
  rw [eqAtFB_eq, eqAtFB_eq, ← e]
  refine sum_congr rfl fun i _ => ?_
  rw [show i+2^9*(j+5*l) = l*rows+(i+2^9*j) by unfold rows; omega]

def repeated (r : List FE2) :=
  sumRangeFE2 9 (fun j => eqAtFB (r.drop 7) (20+j))

theorem allLow (n : Nat) (r : List FE2) (h : n ≤ r.length) :
    lowPair id n r [] = 1 := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    cases r with
    | nil => simp at h
    | cons a r =>
      rw [lowPair, List.drop_nil, ih _ (by simpa using h)]
      simp [eqAtF_succ]
      ring_nf
      rw [show (2 : FE2) = 0 by simpa using CharP.cast_eq_zero FE2 2, mul_zero, add_zero]

theorem repeated_eq (r : List FE2) (h : 7 ≤ r.length) :
    repeated r = ∑ i ∈ range 1152, eqAtF r (2560+i) := by
  rw [repeated, sumRangeFE2_eq, show 1152 = 2^7*9 by decide, sum_range_mulW]
  refine sum_congr rfl fun j _ => ?_
  have e := lowPair_eq id (fun _ _ => rfl) 7 (20+j) 0 r []
  simp only [allLow 7 r h, id_eq, List.drop_nil, eqAtF_nil, one_mul, mul_one] at e
  rw [eqAtFB_eq, ← e]
  refine sum_congr rfl fun i _ => congrArg (eqAtF r) (by omega)

def stateLane (r p : List FE2) (l : Nat) :=
  blocks r p l + repeated r * eqAtFB p (l*rows+2559)

theorem stateLane_eq (r p : List FE2) (l : Nat) (h : 7 ≤ r.length) :
    stateLane r p l = ∑ x ∈ range 3712, eqAtF r x * eqAtFB p (l*rows+physical x) := by
  rw [stateLane, blocks_eq, repeated_eq r h, sum_mul,
    show 3712 = 2560+1152 by decide, sum_range_add]
  refine congrArg₂ (· + ·) (sum_congr rfl fun x hx => ?_) (sum_congr rfl fun x _ => ?_)
  · have := mem_range.mp hx
    rw [eqAtFB_eq, show physical x = x by unfold physical rows; omega]
  · rw [show physical (2560+x) = 2559 by unfold physical rows; omega]

end Packed674.Unified.Terminal.Placement
