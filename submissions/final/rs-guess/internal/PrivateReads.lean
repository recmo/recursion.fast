import PrivateDefect

namespace Packed674.Shared.PrivateGrid
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Ring32 Lvm6.Ring
open Packed674.Unified.Terminal Packed674.Columns14.Internal Packed674.Compact.Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000
noncomputable section

def stackLimbs (s : Stack) := Extra.restrict (fun i => algebraMap K E2 (s i))

theorem limb_at (s : Stack) (i : Nat) (h : i < 2^21) :
    Extra.readLimb i (stackLimbs s) = algebraMap K E2 (s i) := by
  simp only [Extra.readLimb,LinearMap.proj_apply,stackLimbs,Extra.restrict,ite_eq_left h]

theorem stack_word (s : Stack) (a : Nat) (ha : a < 2^20) :
    Extra.readLimb (2*a) (stackLimbs s) +
      (FE2.ofK FK.x).toE2 * Extra.readLimb (2*a+1) (stackLimbs s) =
      algebraMap K E2 (unpackStack32 s a) := by
  rw [limb_at _ _ (by omega),limb_at _ _ (by omega),FE2.toE2_ofK,FK_x_toBF64,
    unpackStack32,map_add,map_mul]
  rfl

theorem private_word (s : Stack) (pub : Nat → K) (a : Nat) (ha : a < 278528) :
    Extra.readWord a (stackLimbs s) = embed (Placement.view s pub) a := by
  have t : a < Placement.trY := by change a < 1048576; omega
  have m : a < 17*Placement.page := ha
  have b : ¬ Placement.isBit a := by unfold Placement.isBit Placement.page; omega
  simp only [Extra.readWord,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    embed,Placement.view,ite_eq_left t,Placement.committed,Placement.moved,ite_eq_left m,
    Placement.bits,ite_eq_right b,add_zero]
  exact stack_word s (393216+a) (by omega)

theorem private_pair (s : Stack) (pub : Nat → K) (a : Nat) (ha : a+1 < 278528) :
    Extra.readPair a (stackLimbs s) = pairAt (Placement.view s pub) a := by
  rw [Extra.readPair,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    private_word s pub a (by omega),private_word s pub (a+1) ha,pairAt]

theorem acc_pair (s : Stack) (pub : Nat → K) :
    Extra.readPair (accStart+88) (stackLimbs s) = (acc (Placement.view s pub)).2 :=
  private_pair _ _ _ (by decide)

theorem output_word (s : Stack) (i : Nat) (hi : i < 4) :
    Extra.readLimb (2*cell i 2501) (stackLimbs s) +
      (FE2.ofK FK.x).toE2 * Extra.readLimb (2*cell i 2501+1) (stackLimbs s) =
      algebraMap K E2 (Placement.Y s 2501 i) := by
  rw [Placement.Y,ite_eq_left (by decide)]
  exact stack_word s (cell i 2501) (by unfold cell; omega)

def evalTerms (s : Stack) (f : Nat → Extra.Form) (ts : Array (Nat × FE2)) :=
  ((ts.toList.map (fun t => t.2.toE2 • f t.1)).sum : Extra.Form) (stackLimbs s)

theorem eval_push (s : Stack) (f : Nat → Extra.Form) (ts : Array (Nat × FE2)) (i : Nat) (c : FE2) :
    evalTerms s f (ts.push (i,c)) = evalTerms s f ts + c.toE2 * f i (stackLimbs s) := by
  simp only [evalTerms,Array.toList_push,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_singleton,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

theorem output_push (s : Stack) (ts : Array (Nat × FE2)) (i : Nat) (hi : i < 4) (c : FE2) :
    let a := 2*cell i 2501
    evalTerms s Extra.readLimb ((ts.push (a,c)).push (a+1,c*FE2.ofK FK.x)) =
      evalTerms s Extra.readLimb ts + c.toE2 * algebraMap K E2 (Placement.Y s 2501 i) := by
  dsimp only
  rw [eval_push,eval_push,toE2_mul',← output_word s i hi,mul_add,← mul_assoc,add_assoc]

theorem eval_extra (e : Extra) (s : Stack) :
    e.linear (stackLimbs s) = evalTerms s Extra.readPair e.terms + evalTerms s Extra.readLimb e.raw := by
  rw [Extra.linear,LinearMap.add_apply]
  rfl

end
end Packed674.Shared.PrivateGrid
