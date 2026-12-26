import ColumnPoint

namespace Packed674.Columns14
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Ring32 Lvm6.Tower32 Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- A two-bit equality tensor, scaled to the tower basis 1, g, Y, gY. -/
def normalizedBit (a : E2) := a / (1+a)
def towerPoint (p : Point E2) : Point E2 :=
  { p with limb := [normalizedBit (ofK2 g),normalizedBit Y]
           sizes := ⟨rfl,p.sizes.2⟩ }

private theorem normalized_pair (a : E2) (ha : a ≠ 1) :
    (1+a)*(1+normalizedBit a) = 1 ∧ (1+a)*normalizedBit a = a := by
  have hn : 1+a ≠ 0 := by
    intro h
    exact ha (by simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right h)
  have he : (1+a)*normalizedBit a = a := by
    rw [normalizedBit,mul_div_cancel₀ _ hn]
  exact ⟨by rw [mul_add,mul_one,he,add_assoc,CharTwo.add_self_eq_zero,add_zero],he⟩

private theorem tower_terms (v : Fin 4 → E2) (p : Point E2) :
    (1+ofK2 g)*(1+Y) * (∑ a : Fin 4, v a * eqAtF (towerPoint p).limb a) =
      v 0 + ofK2 g * v 1 + Y * (v 2 + ofK2 g * v 3) := by
  have hg := normalized_pair (ofK2 g) (fun h => sigma_g (by rw [h,map_one]))
  have hy := normalized_pair Y (fun h => sigma_Y (by rw [h,map_one,map_one]))
  have factor (u x y : E2) : (1+ofK2 g)*(1+Y)*(u*(x*y)) =
      u*((1+ofK2 g)*x*((1+Y)*y)) := by ring
  rw [Fin.sum_univ_four]
  norm_num [towerPoint,eqAtF,show (2 : Fin 4).val = 2 by rfl,
    show (3 : Fin 4).val = 3 by rfl]
  rw [mul_add,mul_add,mul_add]
  simp only [factor,hg.1,hg.2,hy.1,hy.2]
  ring

/-- Evaluate the packed polynomial table at arbitrary lane and row points
with one reindexed evaluation of the source limb MLE. -/
theorem packed_mle (c : FClaim) (hc : Ring.Claim.Mle 21 c.dec) (p : Point E2) (q : Stack)
    (hq : ∀ i < 2^21, c.dec.1 (boolPt 21 i) = ofK2 (q i)) :
    (1+ofK2 g)*(1+Y) * (physical c).dec.1 (towerPoint p).stack =
      ∑ i : Idx, extend (compact q) i *
        (eqAtF p.lanes (i.val%16) * eqAtF p.rows (i.val/16)) := by
  rw [interleaved_mle c hc, Fintype.sum_prod_type, mul_sum, extend_compact]
  refine sum_congr rfl fun i _ => ?_
  let v := fun a : Fin 4 => ofK2 (route q (address (i,a)))
  have he (a : Fin 4) :
      place (fun j => c.dec.1 (boolPt 21 j)) (layout (i,a)).val = v a := by
    simp only [v,route,Equiv.symm_apply_apply,place]
    split
    · rename_i h
      exact hq _ (source_spec (layout (i,a)).isLt h).1
    · exact (map_zero _).symm
  change _ = (v 0 + ofK2 g*v 1 + Y*(v 2+ofK2 g*v 3)) * _
  rw [← tower_terms v p, mul_assoc ((1+ofK2 g)*(1+Y)), sum_mul]
  apply congrArg (fun z : E2 => (1+ofK2 g)*(1+Y)*z)
  refine sum_congr rfl fun a _ => ?_
  rw [he]
  simp only [mul_assoc]
  rfl

end
end Packed674.Columns14

#print axioms Packed674.Columns14.compact_roundtrip
#print axioms Packed674.Columns14.coefficient_zero
#print axioms Packed674.Columns14.compact_holds
#print axioms Packed674.Columns14.recovered_holds
#print axioms Packed674.Columns14.support_mle
#print axioms Packed674.Columns14.interleaved_mle
#print axioms Packed674.Columns14.packed_mle
