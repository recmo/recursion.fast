import PackedBEEPRestrict

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis Adaptive
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def middleView (c : Block) (poly : Array FE2) := message (2^(4+7)) (woven c.alphas (highE poly))

def baseView (b c : Block) (poly : Array FE2) :=
  message (2^(4+(4+7))) (woven b.alphas (woven c.alphas (highE poly)))

theorem suffix_alpha (alphas : Array FE2) (front ws : List FE2)
    (same : alphas.toList = front ++ ws) (size : front.length+ws.length = 12)
    (i : Nat) (hi : i < ws.length) :
    alphas[12-ws.length+i]! = ws.getD i 0 := by
  rw [← Array.getElem!_toList,same,show 12-ws.length+i = front.length+i by omega,
    getElem!_pos _ _ (by simp; omega),List.getElem_append_right (by omega),List.getD_eq_getElem?_getD,
    getElem?_pos ws i hi,Option.getD_some]
  simp

theorem middle_term (a b c : Block) (alphas poly : Array FE2) (hp : 128 ≤ poly.size)
    (ha : alphas.toList = a.alphas ++ b.alphas ++ c.alphas) (z r : FE2) :
    (Term.final ⟨z,r,4⟩ alphas poly).toE2 = r.toE2 * (middleView c poly).eval z.toE2 := by
  rw [terminal_term _ _ _ hp c.alphas rfl (by simp [Block.alphas])
    (suffix_alpha alphas _ _ ha (by simp [Block.alphas])),middleView,← restricted_zero,
    restricted_woven _ _ _ (by decide) _ rfl]

theorem base_term (a b c : Block) (alphas poly : Array FE2) (hp : 128 ≤ poly.size)
    (ha : alphas.toList = a.alphas ++ b.alphas ++ c.alphas) (z r : FE2) :
    (Term.final ⟨z,r,8⟩ alphas poly).toE2 = r.toE2 * (baseView b c poly).eval z.toE2 := by
  rw [List.append_assoc] at ha
  rw [terminal_term _ _ _ hp (b.alphas++c.alphas) rfl (by simp [Block.alphas])
    (suffix_alpha alphas _ _ ha (by simp [Block.alphas])),baseView,← restricted_zero,
    restricted_woven _ _ _ (by decide) _ rfl,restricted_woven _ _ _ (by decide) _ rfl,
    laneScale_append,mul_assoc]
  rfl

end
end Packed674.BEEP
