import PackedBEEPFrontProject

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Basis

-- Keep the linear-map laws generic so kernel reduction never enumerates the base grid.
def weightedLanes {ι : Type} [Fintype ι] (g : ι → Weight) (f : ι → E2) : Weight where
  toFun T := ∑ i : ι, f i * g i T
  map_add' := by
    intro x y
    simp only [map_add,mul_add,sum_add_distrib]
  map_smul' := by
    intro r x
    simp only [map_smul,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem weightedLanes_apply {ι : Type} [Fintype ι] (g : ι → Weight) (f : ι → E2) (T : Tup E2 4) :
    weightedLanes g f T = ∑ i : ι, f i * g i T := rfl

def combineLanes (f : Idx → E2) : Weight :=
  weightedLanes (fun i : Idx => laneCoefficient 4 15 (i.val%16) (i.val/16)) f

def frontWeight (w : Addr → E2) (r : E2) : Weight :=
  combineLanes (fun i => ∑ k : Fin 4, r ^ k.val * column w i k)

theorem frontWeight_apply (w : Addr → E2) (r : E2) (T : Tup E2 4) :
    frontWeight w r T = ∑ i : Idx, (∑ k : Fin 4, r ^ k.val * column w i k) *
      laneCoefficient 4 15 (i.val%16) (i.val/16) T := by
  rw [frontWeight,combineLanes,weightedLanes_apply]

theorem frontWeight_eval (w : Addr → E2) (r : E2) (T : Tup E2 4) :
    frontWeight w r T =
      ∑ i : Idx, (∑ k : Fin 4, r ^ k.val * column w i k) * stackPacked T i := by
  rw [frontWeight_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [stackPacked,interleaved_eq,show bits 0 = 15 from rfl]

theorem front_ignores (w : Addr → E2) (r : E2) : Ignores 15 (frontWeight w r) := by
  intro v a
  rw [frontWeight_apply,frontWeight_apply]
  refine sum_congr rfl fun i _ => ?_
  have hi : i.val/16 < 2^15 := by have hi : i.val < 524288 := i.isLt; omega
  rw [lane_inverse 15 (by decide) (by decide) _ _ _ _ hi,
    lane_exact 15 (by decide) _ _ _ _ hi]

theorem woven_kernel (a : Block) (v : Nat → E2) (i : Nat) :
    woven a.alphas v i = kernel a.alphas i * v (i/16) := by
  rw [woven,← kernel_mod a.alphas i,show a.alphas.length = 4 from rfl,
    lane_kernel a.alphas (by rfl)]
  rfl

theorem lane_view (a b c : Block) (poly : Array FE2) (i : Idx) :
    laneCoefficient 4 15 (i.val%16) (i.val/16)
      (fun x => laneProduct a.alphas x • baseView b c poly) =
    kernel (a.alphas ++ b.alphas ++ c.alphas) i.val * highE poly (i.val/4096) := by
  have hi : i.val/16 < 2^15 := by have hi : i.val < 524288 := i.isLt; omega
  rw [baseView,show 4+(4+7) = 15 from rfl]
  rw [lane_exact 15 (by decide) _ (laneProduct a.alphas) _ _ hi]
  change woven a.alphas (woven b.alphas (woven c.alphas (highE poly))) i.val = _
  rw [woven_kernel,woven_kernel,woven_kernel,kernel_append,kernel_append,
    List.length_append,show a.alphas.length = 4 from rfl,show b.alphas.length = 4 from rfl,
    Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,show (16:Nat)*16*16=4096 from rfl,
    show (2:Nat)^4=16 from rfl,show (2:Nat)^(4+4)=16*16 from rfl,mul_assoc,mul_assoc]
end
end Packed674.BEEP
