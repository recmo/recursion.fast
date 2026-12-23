import SparseStripes

namespace Packed674.Unified.Terminal.Grid.Strides
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 8000

/-- The stream stride is 17. Split the seven-bit offset into 4+3 bits.
    All 17 message lanes share the inner eight-term sum at a+carry. -/
def core (u₁ v₁ : Pages) (p : Array FE2) :=
  Array.ofFn fun q : Fin 17 =>
    sumRangeFE2 8 fun b => m2B (m2B (u₁ b) (v₁ ((q.val+b)%8)))
      (p.getD ((q.val+17*b)/8) 0)

def useCore (u₀ v₀ : Pages) (t : Array FE2) (l : Nat) :=
  sumRangeFE2 16 fun a => m2B (m2B (u₀ a) (v₀ ((a+l)%16))) (t.getD (a+(a+l)/16) 0)

theorem split (lo : List FE2) (h : 4 ≤ lo.length) (i : Nat) :
    eqAtFB lo i = eqAtFB (lo.take 4) (i%16) * eqAtFB (lo.drop 4) (i/16) := by
  have ht : (lo.take 4).length = 4 := by simp [Nat.min_eq_left h]
  simp only [eqAtFB_eq]
  conv_lhs => rw [← List.take_append_drop 4 lo,eqAtF_append,eqAtF_mod (lo.take 4),ht]
  rfl

theorem useCore_eq (r lo : List FE2) (hr : 4 ≤ r.length) (h : 4 ≤ lo.length)
    (p : Array FE2) (l : Nat) (hl : l < 17) :
    useCore (eqAtFB (r.take 4)) (eqAtFB (lo.take 4))
        (core (eqAtFB (r.drop 4)) (eqAtFB (lo.drop 4)) p) l =
      sumRangeFE2 128 fun i =>
        let w := streamBase+l+17*i
        m2B (m2B (eqAtFB r i) (eqAtFB lo (w%128))) (p.getD (w/128-streamBase/128) 0) := by
  simp only [useCore,core,sumRangeFE2_eq,m2B_mul]
  conv_rhs => rw [show 128 = 16*8 by decide,sum_range_mulW,sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have h₁ := mem_range.mp ha
  have hi : a+(a+l)/16 < 17 := by omega
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hi,Option.getD_some,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have h₂ := mem_range.mp hb
  rw [split r hr,split lo h,show (a+16*b)%16=a by omega,show (a+16*b)/16=b by omega,
    show (streamBase+l+17*(a+16*b))%128%16 = (a+l)%16 by unfold streamBase; omega,
    show (streamBase+l+17*(a+16*b))%128/16 = (a+(a+l)/16+b)%8 by unfold streamBase; omega,
    show (streamBase+l+17*(a+16*b))/128-streamBase/128 = (a+(a+l)/16+17*b)/8 by
      unfold streamBase; omega]
  dsimp only
  ac_rfl

end Packed674.Unified.Terminal.Grid.Strides

namespace Packed674.Unified.Terminal.Grid.Strides
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 200000

def weights (v : Pages) (c d : FE2) := prepareGather 17 fun i =>
  (if i < 16 then m2B c (v i) else 0) + (if i = 0 then 0 else m2B d (v (i-1)))

def band (ctx : DotContext) := prepareGather 497 fun i => ctx.page (2499+i)

def cont (w p : Array GatherFactor) (v : Pages) (ctx : DotContext) (c d : FE2) (a : Nat) :=
  if 2499 ≤ a ∧ a ≤ 2979 then dotGFArr w p 0 (a-2499) 17
  else m2B c (sumRangeFE2 16 fun i => m2B (v i) (ctx.page (a+0+i))) +
    m2B d (sumRangeFE2 16 fun i => m2B (v i) (ctx.page (a+1+i)))

theorem cont_eq (v : Pages) (ctx : DotContext) (c d : FE2) (a : Nat) :
    cont (weights v c d) (band ctx) v ctx c d a =
      m2B c (sumRangeFE2 16 fun i => m2B (v i) (ctx.page (a+0+i))) +
      m2B d (sumRangeFE2 16 fun i => m2B (v i) (ctx.page (a+1+i))) := by
  unfold cont weights band
  split
  · rw [gather_sum _ _ _ _ _ _ _ (by decide) (by omega)]
    simp only [Nat.zero_add,add_mul,sum_add_distrib,sumRangeFE2_eq,m2B_mul,mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [sum_range_succ]
      simp only [lt_self_iff_false,↓reduceIte,zero_mul,add_zero]
      refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_left (mem_range.mp hi),show 2499+(a-2499+i)=a+i by omega,mul_assoc]
    · rw [sum_range_succ']
      simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,zero_mul,add_zero]
      refine sum_congr rfl fun i hi => ?_
      rw [show 2499+(a-2499+(i+1))=a+1+i by omega,mul_assoc]
  · rfl

end Packed674.Unified.Terminal.Grid.Strides
