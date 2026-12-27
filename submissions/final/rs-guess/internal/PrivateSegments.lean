import PrivateGroup

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Finset
open Packed674.Columns14.Internal Packed674.Columns14.Internal.Algebra Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
attribute [local irreducible] blocks leftBlocks rightBlocks

def weighted (l : Link) (ρ : E2) : Nat → List E2 → E2
  | _, [] => 0
  | j, v::vs => ρ^(2+j) * ((l.groups.map FE2.toE2).getD j 0 - v) + weighted l ρ (j+1) vs

theorem weighted_append (l : Link) (ρ : E2) (j : Nat) (vs ws : List E2) :
    weighted l ρ j (vs++ws) = weighted l ρ j vs + weighted l ρ (j+vs.length) ws := by
  induction vs generalizing j with
  | nil => simp [weighted]
  | cons v vs ih =>
    rw [List.cons_append,weighted,weighted,ih,add_assoc (_ : E2),List.length_cons,
      show j+1+vs.length = j+(vs.length+1) by omega]

theorem weighted_sum (l : Link) (ρ : E2) (j : Nat) (vs : List E2) :
    weighted l ρ j vs = ∑ i ∈ range vs.length, ρ^(2+(j+i)) *
      ((l.groups.map FE2.toE2).getD (j+i) 0 - vs.getD i 0) := by
  induction vs generalizing j with
  | nil => simp [weighted]
  | cons v vs ih =>
    rw [weighted,List.length_cons,sum_range_succ',ih,add_comm]
    simp only [Nat.add_zero,List.getD_cons_zero,List.getD_cons_succ]
    refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
    rw [show j+1+i = j+(i+1) by omega]

theorem split_zero (n m : Nat) (b p : List E2) (h : p.length = n+m) :
    Algebra.factor (bitsF 0 (n+m)) b p =
      Algebra.factor (bitsF 0 n) b (p.take n) *
        Algebra.factor (bitsF 0 m) (b.drop n) (p.drop n) := by
  induction n generalizing b p with
  | zero => simp [bitsF,Algebra.factor]
  | succ n ih =>
    cases p with
    | nil => simp at h; omega
    | cons t p =>
      rw [Nat.succ_add,bitsF,Algebra.factor,List.take_succ_cons,bitsF,Algebra.factor,
        List.drop_succ_cons]
      rw [Nat.zero_div,ih _ _ (by simp only [List.length_cons] at h; omega),mul_assoc]
      cases b <;> simp

theorem aligned_drop (l : Link) (off n : Nat) (b p : List E2) (ok : aligned l off b p) :
    aligned l (off+n) (b.drop n) (p.drop n) := by
  intro i hi
  rw [List.length_drop] at hi
  obtain ⟨e,g⟩ := ok (n+i) (by omega)
  rw [Nat.add_assoc,e,g,List.drop_drop]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_drop,and_self]

def sequential : Nat → List Block → Prop
  | _, [] => True
  | off, d::ds => d.offset = off ∧ sequential (off+d.width) ds

theorem values_length (z : Nat → K) (ds : List Block) (b p : List E2) :
    (values z ds b p).length = ds.length := by
  induction ds generalizing b p with
  | nil => rfl
  | cons d ds ih => rw [values,List.length_cons,ih,List.length_cons]

theorem segment (l : Link) (ρ : FE2) (s : Stack) (pub : Nat → K)
    (ds : List Block) (members : ∀ d ∈ ds, d ∈ blocks.toList)
    (off : Nat) (seq : sequential off ds) (b p : List E2)
    (len : p.length = sizeOfBlocks ds) (ok : aligned l off b p)
    (t : GroupState) (j : Nat) (idx : t.2.2.2.1 = j) (scale : t.2.1.toE2 = ρ.toE2^(1+j)) :
    let v := ds.foldl (groupStep l ρ) t
    v.2.2.2.1 = j+ds.length ∧ v.2.1.toE2 = ρ.toE2^(1+(j+ds.length)) ∧
    v.2.2.2.2.toE2 = t.2.2.2.2.toE2 * Algebra.factor (bitsF 0 (sizeOfBlocks ds)) b p ∧
    groupValue s v = groupValue s t + weighted l ρ.toE2 j (values (Placement.view s pub) ds b p) := by
  induction ds generalizing off b p t j with
  | nil => simp [idx,scale,sizeOfBlocks,bitsF,Algebra.factor,values,weighted]
  | cons d ds ih =>
    rw [sequential] at seq
    obtain ⟨rfl,seq⟩ := seq
    change p.length = d.width + sizeOfBlocks ds at len
    obtain ⟨del,ev⟩ := one_group l ρ t d (members d (by simp)) s pub b p (by omega) ok
    have sc : (groupStep l ρ t d).2.1.toE2 = ρ.toE2^(1+(j+1)) := by
      change (t.2.1*ρ).toE2 = _
      rw [toE2_mul',scale,← pow_succ,Nat.add_assoc]
    have ix : (groupStep l ρ t d).2.2.2.1 = j+1 := congrArg (· + 1) idx
    obtain ⟨a,c,g,h⟩ := ih (fun e he => members e (List.mem_cons_of_mem _ he))
      _ seq _ _ (by rw [List.length_drop]; omega) (aligned_drop l d.offset d.width b p ok)
      _ (j+1) ix sc
    rw [List.foldl_cons,List.length_cons,show j+(ds.length+1) = j+1+ds.length by omega]
    refine ⟨a,c,?_,?_⟩
    · change _ = _ * Algebra.factor (bitsF 0 (d.width + sizeOfBlocks ds)) b p
      rw [g,del,split_zero _ _ _ _ len,mul_assoc]
    · rw [h,ev,scale,idx,← pow_succ,show 1+j+1 = 2+j by omega,values,weighted,add_assoc]
      rfl

end
end Packed674.Shared.PrivateGrid
