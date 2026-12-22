import PackedBEEPEvaluate

namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters Polynomial Lvm6.Balanced
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
noncomputable section

def scale (z : E2) (alpha : Nat → E2) (n : Nat) : E2 :=
  ∏ i ∈ Finset.range n, (1 + alpha i + alpha i * factorVal z i)

def scaleRun (z : FE2) (alpha : Nat → FE2) (u : FE2) (n : Nat) : FE2 :=
  (List.range n).foldl (fun s i => s * (1 + alpha i + alpha i * (factors z)[i]!)) u

theorem scale_eq (z : FE2) (alpha : Nat → FE2) (u : FE2) (n : Nat) (hn : n ≤ 16) :
    (scaleRun z alpha u n).toE2 = u.toE2 * scale z.toE2 (fun i => (alpha i).toE2) n := by
  induction n with
  | zero => simp [scaleRun,scale]
  | succ n ih =>
    have step : scaleRun z alpha u (n+1) =
        scaleRun z alpha u n * (1 + alpha n + alpha n * (factors z)[n]!) := by
      simp only [scaleRun,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [step,FE2.fe2_mul_eq,ih (by omega)]
    simp only [FE2.toE2_add,FE2.toE2_one,FE2.fe2_mul_eq,factors_spec z n hn,
      scale,Finset.prod_range_succ,mul_assoc]

theorem term_eq (t : Term) (alphas poly : Array FE2) (hs : t.skip + 7 ≤ 16) (hp : 128 ≤ poly.size) :
    (t.final alphas poly).toE2 =
      t.scale.toE2 * scale t.z.toE2 (fun i => alphas[12-t.skip+i]!.toE2) t.skip *
      ∑ i ∈ Finset.range 128, poly[i]!.toE2 * atom t.z.toE2 (2^t.skip*i) := by
  let a := fun i => alphas[12-t.skip+i]!
  have step : t.final alphas poly =
      scaleRun t.z a t.scale t.skip * evaluate7 (factors t.z) t.skip poly := by
    simp only [Term.final,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
      List.forIn_pure_yield_eq_foldl,pure_bind,← List.range_eq_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
    rfl
  rw [step,FE2.fe2_mul_eq,scale_eq _ _ _ _ (by omega),evaluate_spec _ _ hs _ hp]

end
end Packed674.BEEP
