import PackedBEEPRecode

-- Endpoint projection and transfer, adapted from #901 BalancedProof4 and 5.
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis Adaptive Adaptive.DensePruning
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

abbrev PolyWeight := E2[X] →ₗ[E2] E2
abbrev Recode := Tup E2 4 →ₗ[E2] E2[X]

def atField (z : E2) : PolyWeight where
  toFun P := P.eval z
  map_add' := by intros; simp
  map_smul' := by intros; simp [smul_eq_C_mul]

def powerChecks (lam : E2) : List Check → PolyWeight
  | [] => 0
  | c::cs => atField c.z.toE2 + lam • powerChecks lam cs

def transfer (enc : Recode) (W : PolyWeight) (lam : E2) (cs : List Check) :
    Tup E2 4 →ₗ[E2] E2 := (W + lam • powerChecks lam cs).comp enc

theorem power_eval (lam : E2) (cs : List Check) (T : E2[X]) :
    powerChecks lam cs T = (batchPoly (fun c => T.eval c.z.toE2) cs).eval lam := by
  induction cs with
  | nil => simp [powerChecks,batchPoly]
  | cons c cs ih =>
    simp only [powerChecks,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,ih,
      batchPoly,eval_add,eval_C,eval_mul,eval_X]
    rfl

theorem transfer_eval (enc : Recode) (W : PolyWeight) (lam : E2) (cs : List Check)
    (P : Tup E2 4) :
    transfer enc W lam cs P =
      (batchWith (W (enc P)) (fun c => (enc P).eval c.z.toE2) cs).eval lam := by
  simp only [transfer,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,power_eval,batchWith,eval_add,eval_C,eval_mul,eval_X]

def constantTuple : E2[X] →ₗ[E2] Tup E2 0 where
  toFun T := fun _ => T
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def laneProduct {m : Nat} (ws : List FE2) (v : Fin m → Bool) : E2 :=
  ∏ i : Fin m, if v i then (ws.getD i.val 0).toE2 else 1 - (ws.getD i.val 0).toE2

theorem lane_product_cons {m : Nat} (w : FE2) (ws : List FE2) (v : Fin (m+1) → Bool) :
    laneProduct (w :: ws) v =
      (if v 0 then w.toE2 else 1 - w.toE2) * laneProduct ws (Fin.tail v) := by
  rw [laneProduct,Fin.prod_univ_succ,laneProduct]
  simp only [Fin.val_zero,Fin.val_succ,List.getD_cons_zero,List.getD_cons_succ]
  rfl

theorem fold_weight_expand {m : Nat} (W : Tup E2 (m+1) →ₗ[E2] E2)
    (α : E2) (P : Tup E2 m) :
    foldFn W α P =
      W (fun v => (if v 0 then α else 1 - α) • P (Fin.tail v)) := by
  have e : (fun v : Fin (m+1) → Bool => (if v 0 then α else 1 - α) • P (Fin.tail v)) =
      joinT ((1 - α) • P) (α • P) := by
    funext v
    simp only [joinT,Pi.smul_apply]
    split <;> rfl
  rw [e,map_joinT,foldFn_apply]
  simp only [map_smul,smul_eq_mul]

def Block.alphas (b : Block) := [b.first.a,b.second.a,b.third.a,b.last.a]

def projected (b : Block) (W : Tup E2 4 →ₗ[E2] E2) : PolyWeight :=
  (foldFn (foldFn (foldFn (foldFn W b.first.a.toE2) b.second.a.toE2) b.third.a.toE2)
    b.last.a.toE2).comp constantTuple

theorem projected_eq {k : Fin 3} (x : Position k → Word) (s : LayerState x 4) (b : Block) (T : E2[X]) :
    (endpoint x s b).weight (fun _ => T) = projected b s.weight T := rfl

theorem projected_expand (b : Block) (W : Tup E2 4 →ₗ[E2] E2) (T : E2[X]) :
    projected b W T = W (fun v => laneProduct b.alphas v • T) := by
  simp only [projected,LinearMap.comp_apply,constantTuple,LinearMap.coe_mk,AddHom.coe_mk,
    fold_weight_expand]
  apply congrArg W
  funext v
  rw [Block.alphas,lane_product_cons,lane_product_cons,lane_product_cons,lane_product_cons]
  simp [laneProduct,mul_smul]

theorem transfer_message (b : Block) (W : Tup E2 4 →ₗ[E2] E2) (l : Fin 3)
    (n : Nat) (r : E2) (ss : List Check) (T : Tup E2 4) :
    transfer (lowRecode 4 (bits l) n) (projected b W) r ss T =
      (batchWith (projected b W (message n (interleaved l T)))
        (fun s => (message n (interleaved l T)).eval s.z.toE2) ss).eval r := by
  rw [transfer_eval,recode_eq]

end
end Packed674.BEEP
