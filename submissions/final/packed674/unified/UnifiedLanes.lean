import UnifiedScalarOpt

namespace Packed674.Unified.Terminal.Placement
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm6.Tower32 Finset
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def Read.linear (p : List FE2) : Read → FE2
  | .tap i => eqAtFB p i
  | .const _ => 0
  | .add a b => a.linear p + b.linear p

theorem tap_bits (p : List FE2) (i : Nat) :
    eqPtF (bitsF i 21) p = eqAtF (p.take 21) i := by
  apply FE2.toE2_injective
  rw [toE2_eqPtF, toE2_eqAtF, List.map_take, ← C44.eqPt_bitsF']
  exact congrArg (fun a => eqPt a (p.map FE2.toE2)) (by
    simpa only [← coe_tE] using map_bitsF tE i 21)

theorem Read.factor (r : Read) (c : Nat) (hc : c < 2) (p : List FE2) :
    r.weightF c p = eqAtFB (p.take 1) c * r.linear ((p.take 21).drop 1) := by
  induction r with
  | tap i =>
    rw [weightF, linear, tap_bits, eqAtFB_eq, eqAtFB_eq]
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · rw [Nat.add_zero, eqEven, List.take_take]; rfl
    · rw [eqOdd, List.take_take]; rfl
  | const _ => simp [linear, weightF]
  | add a b ha hb => rw [linear, weightF, ha, hb, mul_add]

def laneScale (col : Nat → Nat → FE2) (p : List FE2) (l : Nat) :=
  col 0 l * eqAtFB (p.take 1) 0 + col 1 l * eqAtFB (p.take 1) 1

def laneSum (top : Bool) (r p : List FE2) (l : Nat) :=
  ∑ x ∈ range 3712, eqAtF r x * (readAt top (x+4096*l)).linear p

def contracted (top : Bool) (r : List FE2) (col : Nat → Nat → FE2) (p : List FE2) :=
  ∑ l ∈ range 150, laneScale col p l * laneSum top r ((p.take 21).drop 1) l

theorem contract_eq (top : Bool) (claim : KClaimF) (k : Fin 32) (p r : List FE2)
    (col : Nat → Nat → FE2)
    (hz : ∀ c l, 150 ≤ l → col c l = 0)
    (hw : ∀ i : Fin (2^21), spFrobWtBF 0 claim k (bitsF i.val 21) =
      if i.val / 2 % 4096 < 3712 then eqAtF r (i.val / 2 % 4096) * col (i.val % 2) (i.val / 2 / 4096) else 0) :
    physicalF top claim k p = contracted top r col p := by
  unfold physicalF
  simp_rw [hw]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    (if i / 2 % 4096 < 3712 then eqAtF r (i / 2 % 4096) * col (i % 2) (i / 2 / 4096) else 0) *
      (readAt top (i / 2)).weightF (i % 2) p) (2^21)]
  rw [show 2^21 = 2*(4096*256) by decide, sum_range_two_mulW, sum_range_mulW]
  unfold contracted
  rw [show 256 = 150 + 106 by decide, sum_range_add]
  have atLane (x l : Nat) (hx : x < 4096) :
      (x + 4096*l) % 4096 = x ∧ (x + 4096*l) / 4096 = l := by omega
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide : 1 < 2),
    Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt (by decide : 1 < 2),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_mod_right, Nat.add_zero]
  rw [show 4096 = 3712 + 384 by decide]
  refine Eq.trans (congrArg₂ (· + ·) ?_ (show _ = (0 : FE2) from ?_)) (add_zero _)
  · refine sum_congr rfl fun l _ => ?_
    rw [sum_range_add, laneSum, mul_sum]
    refine Eq.trans (congrArg₂ (· + ·) ?_ (show _ = (0 : FE2) from ?_)) (add_zero _)
    · refine sum_congr rfl fun x hx => ?_
      have h := mem_range.mp hx
      obtain ⟨a,b⟩ := atLane x l (by omega)
      rw [a,b,ite_eq_left h,ite_eq_left h, Read.factor _ 0 (by decide), Read.factor _ 1 (by decide)]
      unfold laneScale
      ring
    · refine sum_eq_zero fun x hx => ?_
      have := mem_range.mp hx
      obtain ⟨a,b⟩ := atLane (3712+x) l (by omega)
      simp [a, show ¬3712+x < 3712 by omega]
  · refine sum_eq_zero fun l _ => sum_eq_zero fun x hx => ?_
    obtain ⟨a,b⟩ := atLane x (150+l) (mem_range.mp hx)
    simp [b, hz _ _ (Nat.le_add_right 150 l)]

end Packed674.Unified.Terminal.Placement
