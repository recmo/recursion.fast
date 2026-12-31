import OpeningTrace76Verified
import OpeningTrace76Front
import PrivateSwitch

namespace Trial.Entry.Opening.Trace
open RecursionFast LeanVM.Parameters Lvm Lvm6 Lvm6.Balanced Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Machine Basis BEEP Adaptive Machine.Future Columns14
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def First.ws (a : First) := [a.first.a,a.second.a,a.third.a,a.last.a]

def First.send (a : First) (W : Weight) (r : FE2) (ss : List Adaptive.Check) :=
  transfer (lowRecode 4 (bits 1) (97*2^8)) (a.projected W) r.toE2 ss

theorem First.middle_term (a : First) (b c : BEEP.Block) (alphas poly : Array FE2) (hp : 128 ≤ poly.size)
    (ha : alphas.toList = a.ws ++ b.alphas ++ c.alphas) (z r : FE2) :
    (Term.final ⟨z,r,4⟩ alphas poly).toE2 = r.toE2 * (middleView c poly).eval z.toE2 := by
  rw [terminal_term _ _ _ hp c.alphas rfl (by simp [BEEP.Block.alphas])
    (suffix_alpha alphas _ _ ha (by simp [BEEP.Block.alphas, First.ws])),middleView,← restricted_zero,
    restricted_woven _ _ _ (by decide) _ rfl]

theorem First.base_term (a : First) (b c : BEEP.Block) (alphas poly : Array FE2) (hp : 128 ≤ poly.size)
    (ha : alphas.toList = a.ws ++ b.alphas ++ c.alphas) (z r : FE2) :
    (Term.final ⟨z,r,8⟩ alphas poly).toE2 = r.toE2 * (baseView b c poly).eval z.toE2 := by
  rw [List.append_assoc] at ha
  rw [terminal_term _ _ _ hp (b.alphas++c.alphas) rfl (by simp [BEEP.Block.alphas])
    (suffix_alpha alphas _ _ ha (by simp [BEEP.Block.alphas, First.ws])),baseView,← restricted_zero,
    restricted_woven _ _ _ (by decide) _ rfl,restricted_woven _ _ _ (by decide) _ rfl,
    laneScale_append,mul_assoc]
  rfl
theorem First.terminal_projection (W : Weight) (a : First) (b c : BEEP.Block) (r s t u : FE2)
    (p q : Array FE2) (xs ys : List Adaptive.Check) (alphas poly : Array FE2)
    (ha : alphas.toList = a.ws ++ b.alphas ++ c.alphas) :
    BEEP.projected c (Columns14.transmit 4 2 b (a.send W r xs) s ys) (message 101 (highE poly)) =
      a.projected W (baseView b c (terminalPad poly 97)) +
        finalSum alphas (terminalPad poly 97) (Columns14.mix 4 s q u (Columns14.mix 8 r p t #[] xs).2.1 ys).2.1 := by
  have hp : 128 ≤ (terminalPad poly 97).size := by simp [terminalPad]
  rw [BEEP.projected_expand,Columns14.transmit,transfer_eval,show bits 2 = 7 from rfl,
    show 97*2^4 = (1552:Nat) from rfl,middle_short,
    batchWith,eval_add,eval_C,eval_mul,eval_X,BEEP.projected_expand,First.send,transfer_eval,
    show bits 1 = 11 from rfl,show 97*2^8 = (24832:Nat) from rfl,base_short,
    batchWith,eval_add,eval_C,eval_mul,eval_X,Columns14.mix,
    short_sum_read 4 s q ys _ alphas _ _ (First.middle_term a b c alphas _ hp ha),Columns14.mix,
    short_sum_read 8 r p xs _ alphas _ _ (First.base_term a b c alphas _ hp ha)]
  simp [finalSum,add_assoc]

end
end Trial.Entry.Opening.Trace
