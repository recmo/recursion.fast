import PackedBEEPViews

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis Adaptive
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

abbrev Weight := Tup E2 4 →ₗ[E2] E2

def transmit (n : Nat) (W : Weight) (a : Block) (r : FE2) (ss : List Check) : Weight :=
  transfer (lowRecode 4 n (2^(4+n))) (projected a W) r.toE2 ss

def weighted (r : FE2) (ss : List Check) (T : E2[X]) :=
  r.toE2 * (batchPoly (fun s => T.eval s.z.toE2) ss).eval r.toE2

theorem middle_project (W : Weight) (b c : Block) (r : FE2) (ss : List Check) (poly : Array FE2) :
    projected c (transmit 7 W b r ss) (terminalPoly poly) =
      projected b W (middleView c poly) + weighted r ss (middleView c poly) := by
  rw [projected_expand,transmit,transfer_eval]
  have e : lowRecode 4 7 (2^(4+7)) (fun v => laneProduct c.alphas v • terminalPoly poly) =
      middleView c poly := recode_lane 7 (by decide) (by decide) (highE poly) _
  rw [e,batchWith,eval_add,eval_C,eval_mul,eval_X]
  rfl

theorem base_project (W : Weight) (a b c : Block) (r : FE2) (ss : List Check) (poly : Array FE2) :
    projected b (transmit 11 W a r ss) (middleView c poly) =
      projected a W (baseView b c poly) + weighted r ss (baseView b c poly) := by
  rw [projected_expand,transmit,transfer_eval]
  have e : lowRecode 4 11 (2^(4+11)) (fun v => laneProduct b.alphas v • middleView c poly) =
      baseView b c poly := recode_exact 11 (by decide) (woven c.alphas (highE poly)) _
  rw [e,batchWith,eval_add,eval_C,eval_mul,eval_X]
  rfl

def finalSum (alphas poly : Array FE2) (ts : Array Term) :=
  (ts.toList.map fun t => (t.final alphas poly).toE2).sum

theorem final_sum_read (n : Nat) (r : FE2) (tail : Array FE2) (ss : List Check) (st : MixState)
    (alphas poly : Array FE2) (T : E2[X])
    (evalTerm : ∀ z u, (Term.final ⟨z,u,n-7⟩ alphas poly).toE2 = u.toE2 * T.eval z.toE2) :
    finalSum alphas poly (ss.foldl (mixStep n r tail) st).2.1 =
      finalSum alphas poly st.2.1 + st.2.2.toE2 * (batchPoly (fun s => T.eval s.z.toE2) ss).eval r.toE2 := by
  induction ss generalizing st with
  | nil => simp [batchPoly]
  | cons s ss ih =>
    rw [List.foldl_cons,ih]
    simp only [mixStep,finalSum,Array.toList_push,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_singleton,evalTerm,FE2.fe2_mul_eq,batchPoly,eval_add,eval_C,eval_mul,eval_X]
    ring

theorem terminal_projection (W : Weight) (a b c : Block) (r s t u : FE2)
    (p q : Array FE2) (xs ys : List Check) (alphas poly : Array FE2)
    (hp : 128 ≤ poly.size) (ha : alphas.toList = a.alphas ++ b.alphas ++ c.alphas) :
    projected c (transmit 7 (transmit 11 W a r xs) b s ys) (terminalPoly poly) =
      projected a W (baseView b c poly) +
        finalSum alphas poly (mix 11 s q u (mix 15 r p t #[] xs).2.1 ys).2.1 := by
  rw [middle_project,base_project,mix,
    final_sum_read 11 s q ys _ alphas poly (middleView c poly) (middle_term a b c alphas poly hp ha),mix,
    final_sum_read 15 r p xs _ alphas poly (baseView b c poly) (base_term a b c alphas poly hp ha)]
  simp [finalSum,weighted,add_assoc]

end
end Packed674.BEEP
