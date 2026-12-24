import PackedBEEPFrontMLE

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Lvm6.Tower32 Lvm6.Ring32 Lvm6.Subfield32

theorem kernel_pair (a b : FE2) (u : Fin 4) :
    kernel [a,b] u.val =
      ![(1+a.toE2)*(1+b.toE2), a.toE2*(1+b.toE2),
        (1+a.toE2)*b.toE2,a.toE2*b.toE2] u := by
  fin_cases u <;> simp [kernel_cons,kernel_empty,sub_eq_add_neg,CharTwo.neg_eq]

def dualData (f : FE2 → FE2) (z y : FE2) : FE2 × FE2 × FE2 :=
  let sz := f z
  let sy := f (f y)
  ((sz+1)⁻¹,(sy+1)⁻¹,(sz+1)*(sy+1)*(z+sz)⁻¹*(y+sy)⁻¹)

theorem dualData_spec (s : E2 ≃+* E2) (f : FE2 → FE2) (ok : ∀ a, (f a).toE2 = s a.toE2) (z y : FE2) :
    (dualData f z y).1.toE2 = coord s z.toE2 ∧
    (dualData f z y).2.1.toE2 = coord (s.trans s) y.toE2 ∧
    (dualData f z y).2.2.toE2 = factor s z.toE2 * factor (s.trans s) y.toE2 := by
  simp only [dualData,FE2.toE2_inv,FE2.fe2_mul_eq,FE2.toE2_add,FE2.toE2_one,ok,
    coord,factor,RingEquiv.trans_apply]
  exact ⟨trivial,trivial,by ring⟩

theorem dual_apply (s : E2 ≃+* E2) (f : FE2 → FE2) (ok : ∀ a, (f a).toE2 = s a.toE2)
    (z y : FE2) (a b : E2) (hz : z.toE2 = a) (hy : y.toE2 = b)
    (na : a ≠ s a) (nb : b ≠ s (s b)) (u : Fin 4) :
    (dualData f z y).2.2.toE2 * kernel [(dualData f z y).1,(dualData f z y).2.1] u.val =
      ![low s a * low (s.trans s) b, high s a * low (s.trans s) b,
        low s a * high (s.trans s) b, high s a * high (s.trans s) b] u := by
  obtain ⟨x,v,w⟩ := dualData_spec s f ok z y
  rw [hz] at x w
  rw [hy] at v w
  rw [kernel_pair,w,x,v]
  exact (Packed674.tensor s (s.trans s) a b na nb u).symm

theorem dual_coordinates : dualCoordinates = dualData twist32 (FE2.ofK FK.x) ⟨0,1⟩ := rfl

theorem dual_spec (u : Fin 4) :
    dualCoordinates.2.2.toE2 * kernel [dualCoordinates.1,dualCoordinates.2.1] u.val = dual u := by
  have hz : (FE2.ofK FK.x).toE2 = ofK2 g := by rw [FE2.toE2_ofK,FK_x_toBF64]; rfl
  rw [dual_coordinates,dual]
  exact dual_apply sigma twist32 twist_correct (FE2.ofK FK.x) ⟨0,1⟩ (ofK2 g) Y hz rfl sigma_g sigma_Y u

end
end Packed674.BEEP
