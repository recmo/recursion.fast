import PrivateEndpoint

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Finset
open Packed674.Columns14.Internal Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
noncomputable section

theorem mask_bounds :
    blocks.toList.all (fun b => b.addr.toList.all (fun a => decide (a+1 < 278528))) = true := by
  decide +kernel

attribute [local irreducible] blocks

theorem mask_bound (b : Block) (hb : b ∈ blocks.toList) (m : Nat) (hm : m < b.addr.size) :
    b.addr[m]! + 1 < 278528 := by
  have h := List.all_eq_true.mp mask_bounds b hb
  rw [getElem!_pos b.addr m hm]
  exact of_decide_eq_true (List.all_eq_true.mp h b.addr[m] (by simp))

def pushMasks (b : Block) (c : Array FE2) (scale : FE2) (ts : Terms) (n : Nat) :=
  (List.range' 1 n).foldl (fun (t : Terms) m => t.push (b.addr[m]!,scale*c[m]!)) ts

def maskTerm (z : Nat → K) (b : Block) (c : Array FE2) (i : Nat) :=
  c[i]!.toE2 * Algebra.readCell (pairAt z) b i

theorem push_sum (s : Stack) (pub : Nat → K) (b : Block) (hb : b ∈ blocks.toList)
    (c : Array FE2) (scale : FE2) (ts : Terms) (n : Nat) (hn : n < b.addr.size) :
    evalTerms s Extra.readPair (pushMasks b c scale ts n) =
      evalTerms s Extra.readPair ts +
      scale.toE2 * ∑ i ∈ range n, maskTerm (Placement.view s pub) b c (i+1) := by
  induction n with
  | zero => simp [pushMasks]
  | succ n ih =>
    have h := ih (by omega)
    rw [pushMasks,List.range'_1_concat,List.foldl_append,List.foldl_cons,List.foldl_nil,
      ← pushMasks,eval_push,h,show 1+n = n+1 by omega,private_pair s pub _ (mask_bound b hb _ hn),
      toE2_mul',sum_range_succ,mul_add,add_assoc,mul_assoc]
    have hi : n+1 < b.addr.size := hn
    simp only [maskTerm,Algebra.readCell,Nat.succ_ne_zero,ite_false,Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hi,Option.getD_some,getElem!_pos b.addr (n+1) hi]

theorem dot_sum (z : Nat → K) (b : Block) (c : Array FE2) :
    Algebra.dot (c.toList.map FE2.toE2) (Algebra.readCell (pairAt z) b) =
      ∑ i ∈ range c.size, maskTerm z b c i := by
  let w := Algebra.readCell (pairAt z) b
  have h : (c.toList.map FE2.toE2).zipWith (· * ·) ((List.range c.size).map w) =
      List.ofFn (fun i : Fin c.size => maskTerm z b c i.val) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    have lt : i < c.size := by simpa using hj
    simp only [List.getElem_zipWith,List.getElem_map,List.getElem_range,
      Array.getElem_toList,List.getElem_ofFn,maskTerm,getElem!_pos c i lt,w]
  rw [Algebra.dot,List.length_map,Array.length_toList,h,List.sum_ofFn,Fin.sum_univ_eq_sum_range]

theorem mask_dot (s : Stack) (pub : Nat → K) (b : Block) (hb : b ∈ blocks.toList)
    (c : Array FE2) (hc : c.size = b.addr.size) (scale y target : FE2) (ts : Terms) :
    evalTerms s Extra.readPair (pushMasks b c scale ts (b.addr.size-1)) -
      (target + scale*(y+c[0]!)).toE2 =
    (evalTerms s Extra.readPair ts - target.toE2) + scale.toE2 *
      (y.toE2 - Algebra.dot (c.toList.map FE2.toE2)
        (Algebra.readCell (pairAt (Placement.view s pub)) b)) := by
  have good := Algebra.physical_layout.2.2.1 b hb
  simp only [correct,Bool.and_eq_true,beq_iff_eq] at good
  have pos : 0 < b.addr.size := good.1.1.symm ▸ Nat.two_pow_pos _
  rw [push_sum s pub b hb c scale ts _ (by omega),dot_sum,hc]
  have h (f : Nat → E2) : ∑ i ∈ range b.addr.size, f i =
      (∑ i ∈ range (b.addr.size-1), f (i+1)) + f 0 := by
    exact (congrArg (fun n => ∑ i ∈ range n, f i) (show b.addr.size = b.addr.size-1+1 by omega)).trans
      (sum_range_succ' f _)
  rw [h (maskTerm _ _ _),show maskTerm (Placement.view s pub) b c 0 = c[0]!.toE2 by
    simp [maskTerm,Algebra.readCell]]
  simp only [toE2_add',toE2_mul',sub_eq_add_neg,CharTwo.neg_eq]
  ring

end
end Packed674.Shared.PrivateGrid
