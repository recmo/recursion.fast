import UnifiedWeightFast
import Lvm6VM2K

namespace Packed674.Unified.Terminal.Placement
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm6.Tower32 Finset
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

/-- Pair the common low digits of two equality tables. Empty lists supply
    unit weights also when the argument lengths are not those of the prover. -/
def lowPair (f : FE2 → FE2) : Nat → List FE2 → List FE2 → FE2
  | 0, _, _ => 1
  | n+1, r, p =>
    (f (eqAtF (r.take 1) 0) * eqAtF (p.take 1) 0 +
      f (eqAtF (r.take 1) 1) * eqAtF (p.take 1) 1) *
      lowPair f n (r.drop 1) (p.drop 1)

theorem eqEven (r : List FE2) (i : Nat) :
    eqAtF r (2*i) = eqAtF (r.take 1) 0 * eqAtF (r.drop 1) i := by
  cases r with
  | nil => simp
  | cons a r => simp [eqAtF_succ]

theorem eqOdd (r : List FE2) (i : Nat) :
    eqAtF r (2*i+1) = eqAtF (r.take 1) 1 * eqAtF (r.drop 1) i := by
  cases r with
  | nil => simp
  | cons a r => simp [eqAtF_odd,eqAtF_succ]

theorem lowPair_eq (f : FE2 → FE2) (hf : ∀ a b, f (a*b) = f a * f b)
    (n a b : Nat) (r p : List FE2) :
    ∑ i ∈ range (2^n), f (eqAtF r (i+2^n*a)) * eqAtF p (i+2^n*b) =
      lowPair f n r p * (f (eqAtF (r.drop n) a) * eqAtF (p.drop n) b) := by
  induction n generalizing r p with
  | zero => simp [lowPair]
  | succ n ih =>
    rw [sum_cube_succW, lowPair, mul_assoc]
    rw [show n+1 = 1+n by omega, ← List.drop_drop, ← List.drop_drop]
    rw [← ih, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have e (x : Nat) : 2*i+2^(1+n)*x = 2*(i+2^n*x) := by rw [pow_add]; ring
    have o (x : Nat) : 2*i+1+2^(1+n)*x = 2*(i+2^n*x)+1 := by rw [pow_add]; ring
    rw [e,e,o,o,eqEven,eqEven,eqOdd,eqOdd,hf,hf]
    ring

private theorem inv_mul (k : Nat) (a b : FE2) :
    invFrobFE2 k (a*b) = invFrobFE2 k a * invFrobFE2 k b := by
  apply FE2.toE2_injective
  simp only [toE2_invFrobFE2, toE2_mul', invFrobE2_mul]

def planePage (k : Fin 32) (r : List FE2) (d : Nat) : FE2 :=
  if h : 32 ≤ d ∧ d < 45 then
    invFrobFE2 k.val (eqAtFB r d) * tau32FE2 ⟨d-32, by omega⟩
  else 0

def planeOpt (r : List FE2) (k : Fin 32) (p : List FE2) : FE2 :=
  lowPair (invFrobFE2 k.val) 14 r p * eqAtFB (p.drop 14) 127 *
    sumRangeFE2 128 (planePage k (r.drop 14))

theorem planeOpt_eq (r : List FE2) (k : Fin 32) (p : List FE2) :
    planeOpt r k p = planeF r k p := by
  rw [planeOpt, planeF, show 2^21 = 2^14 * 128 by decide, sum_range_mulW,
    sumRangeFE2_eq, mul_sum, eqAtFB_eq]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : 32 ≤ d ∧ d < 45
  · let t : Fin 32 := ⟨d-32, by omega⟩
    have hh := lowPair_eq (invFrobFE2 k.val) (inv_mul _) 14 d 127 r p
    have h : ∀ i ∈ range (2^14), planeTermF (i+2^14*d) r k p =
        invFrobFE2 k.val (eqAtF r (i+2^14*d)) * eqAtF p (i+2^14*127) * tau32FE2 t := by
      intro i hi
      have hi' := mem_range.mp hi
      have hb : isBit (i+2^14*d) := by unfold isBit page; omega
      have hq : (i+2^14*d)/page = d := by unfold page; omega
      have hr : 2*bitBase+(i+2^14*d)%page = i+2^14*127 := by unfold bitBase page; omega
      rw [planeTermF, dite_eq_left hb]
      dsimp only
      rw [hr, mul_right_comm]
      refine congrArg (_ * ·) (congrArg tau32FE2 ?_)
      exact Fin.ext (congrArg (· - 32) hq)
    rw [sum_congr rfl h, ← sum_mul, hh, planePage, dite_eq_left hd, eqAtFB_eq]
    dsimp only [t]
    ring
  · rw [planePage, dite_eq_right hd, mul_zero]
    symm
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    have hb : ¬ isBit (i+2^14*d) := by unfold isBit page; omega
    rw [planeTermF, dite_eq_right hb]

end Packed674.Unified.Terminal.Placement
