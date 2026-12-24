import UnifiedDotState

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

private theorem cut_pair (f : FE2 → FE2) (n : Nat) (r p : List FE2) :
    lowPair f n (r.take n) p = lowPair f n r p := by
  induction n generalizing r p with
  | zero => rfl
  | succ n ih =>
    cases r with
    | nil => simp
    | cons a r =>
      rw [List.take_succ_cons,lowPair,lowPair]
      simp only [List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,ih]

private theorem inv_mul (k : Nat) (a b : FE2) :
    invFrobFE2 k (a*b) = invFrobFE2 k a * invFrobFE2 k b := by
  apply FE2.toE2_injective
  simp only [toE2_invFrobFE2, toE2_mul', invFrobE2_mul]

private theorem inv_one (k : Nat) : invFrobFE2 k 1 = 1 := by
  apply FE2.toE2_injective
  simp [toE2_invFrobFE2,invFrobE2_one]

/-- Boolean address bits 8..13 are the only unfixed middle digits
    in the final bit-plane page. Its top middle digit is always set. -/
def planeDot (r : List FE2) (k : Fin 32) : Projection :=
  let fixed := sumRangeFE2 128 (planePage k (r.drop 14))
  let f := invFrobFE2 k.val
  let rl := r.take 14
  let weights := Array.ofFn fun i : Fin 64 => f (eqAtFB (rl.drop 8) i.val)
  fun lo hi vs =>
    lowPair f 8 rl lo * eqAtFB hi 63 * fixed *
      sumRangeFE2 64 (fun i => weights.getD i 0 * vs.getD (i+64) 0)

private theorem plane_expand (r p : List FE2) (k : Fin 32) :
    planeOpt r k p =
      (∑ i ∈ range (2^14), invFrobFE2 k.val (eqAtF (r.take 14) i) * eqAtF p (i+2^14*127)) *
        sumRangeFE2 128 (planePage k (r.drop 14)) := by
  have h := lowPair_eq (invFrobFE2 k.val) (inv_mul _) 14 0 127 (r.take 14) p
  simp only [Nat.mul_zero,add_zero,cut_pair,
    List.drop_eq_nil_of_le (show (r.take 14).length ≤ 14 by simp),eqAtF_nil,inv_one,one_mul] at h
  rw [h,planeOpt,eqAtFB_eq]

theorem planeDot_eq (r : List FE2) (k : Fin 32) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) :
    planeDot r k lo hi vs = dot7 (planeOpt r k) lo hi vs.toList := by
  have right (f : List FE2 → FE2) (v : FE2) :
      dot7 (fun p => f p * v) lo hi vs.toList = dot7 f lo hi vs.toList * v := by
    simp only [dot7,sumR_eq_sum',sum_mul]
    exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
  conv_rhs => arg 1; ext p; rw [plane_expand]
  rw [right,dot_sum (2^14) (fun i p => invFrobFE2 k.val (eqAtF (r.take 14) i) *
    eqAtF p (i+2^14*127)),show (2:Nat)^14 = 2^8*64 by decide,sum_range_mulW,sum_mul]
  simp only [planeDot,sumRangeFE2_eq,eqAtFB_eq]
  rw [mul_sum]
  refine sum_congr rfl fun i hi' => ?_
  have hi'' := mem_range.mp hi'
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hi'',Option.getD_some]
  have h := lowPair_eq (invFrobFE2 k.val) (inv_mul _) 8 i 0 (r.take 14) lo
  simp only [Nat.mul_zero,add_zero,List.drop_eq_nil_of_le (le_of_eq hlo),eqAtF_nil,mul_one] at h
  rw [show ∀ (a b c d e : FE2), a*b*c*(d*e) = (a*d)*(b*e)*c by intros; ring,
    ← h,sum_mul]
  refine congrArg (· * _) ?_
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [dot7_scale,dot_at,hlo,eqAtF_mod lo (j+2^8*i+2^8*64*127),hlo,
    show (j+2^8*i+2^8*64*127)%2^8=j by omega,
    show (j+2^8*i+2^8*64*127)/2^8/128=63 by omega,
    show (j+2^8*i+2^8*64*127)/2^8%128=i+64 by omega]
  ac_rfl

end Packed674.Unified.Terminal.Grid
