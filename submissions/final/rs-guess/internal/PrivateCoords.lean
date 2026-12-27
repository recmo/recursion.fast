import PrivateMasks

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V
open Packed674.Columns14.Internal Packed674.Columns14.Internal.Algebra
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section

def weightAt (l : Link) (j : Nat) : Option FE2 :=
  if j < 15 then some (l.weights.getD j 0)
  else if 23 ≤ j ∧ j < 38 then some (l.weights.getD (j-8) 0) else none

def aligned (l : Link) (off : Nat) (b p : List E2) :=
  ∀ i < p.length, (l.point.getD (off+i) 0).toE2 = p.getD i 0 ∧
    (weightAt l (off+i)).map FE2.toE2 = (b.drop i).head?

def decodedTable (v : FE2 × Array FE2) := (v.1.toE2,v.2.toList.map FE2.toE2)

theorem coord_step (l : Link) (t : FE2 × Array FE2) (j : Nat) (u : E2) :
    let f := forms ((weightAt l j).map FE2.toE2) (l.point.getD j 0).toE2
    decodedTable (coordStep l t j) =
      ((decodedTable t).1 * f.1,double (decodedTable t).2 (f.1,f.2,u)) := by
  unfold coordStep
  rw [← weightAt]
  simp only [decodedTable,forms,double,Array.toList_append,
    Array.toList_map,List.map_append,List.map_map,Function.comp_def,toE2_mul',toE2_add',toE2_one']
  cases h : weightAt l j <;> simp [mul_comm]

theorem coord_fold (l : Link) (off : Nat) (a b p : List E2) (d : FE2)
    (len : a.length = p.length) (ok : aligned l off b p) (n : Nat) (hn : n ≤ p.length) :
    let v := (List.range' off n).foldl (coordStep l) (d,#[1])
    let cs := coords (a.take n) b (p.take n)
    decodedTable v = (d.toE2 * delta cs,Algebra.coefficients cs) := by
  induction n with
  | zero => simp [decodedTable,delta,coords,Algebra.coefficients]
  | succ n ih =>
    have hp : n < p.length := hn
    have ha : n < a.length := by omega
    obtain ⟨e,g⟩ := ok n hp
    rw [show p.getD n 0 = p[n] by simp [List.getD_eq_getElem?_getD,hp]] at e
    dsimp only
    rw [List.range'_1_concat,List.foldl_append,List.foldl_cons,List.foldl_nil,
      coord_step _ _ _ a[n],ih (by omega),e,g,List.take_succ_eq_append_getElem ha,
      List.take_succ_eq_append_getElem hp,coords_snoc _ _ _ _ _ (by simp [len])]
    simp only [List.length_take,min_eq_left hp.le,delta,Algebra.coefficients,List.map_append,List.map_cons,List.map_nil,
      List.prod_append,List.prod_cons,List.prod_nil,mul_one,List.foldl_append,
      List.foldl_cons,List.foldl_nil,mul_assoc]

attribute [local irreducible] blocks Algebra.coefficients coords Algebra.factor pointOf coordStep

theorem table_spec (l : Link) (d : Block) (hd : d.addr.size = 2^d.width)
    (z : Nat → K) (b p : List E2) (len : d.width ≤ p.length) (ok : aligned l d.offset b p)
    (u : FE2) :
    let v := (List.range' d.offset d.width).foldl (coordStep l) (u,#[1])
    v.2.size = d.addr.size ∧
    v.1.toE2 = u.toE2 * Algebra.factor (bitsF 0 d.width) b (p.take d.width) ∧
    v.2.toList.map FE2.toE2 = Algebra.coefficients (coords (pointOf z d) b (p.take d.width)) := by
  have n : (p.take d.width).length = d.width := by rw [List.length_take,min_eq_left len]
  have h := coord_fold l d.offset (pointOf z d) b (p.take d.width) u
    ((point_size z d).trans n.symm) (by
      intro i hi
      have m : i < d.width := lt_of_lt_of_eq hi n
      obtain ⟨e,g⟩ := ok i (lt_of_lt_of_le m len)
      refine ⟨?_,g⟩
      rw [e]
      simp only [List.getD_eq_getElem?_getD,List.getElem?_take,ite_eq_left m])
    d.width n.ge
  dsimp only [decodedTable] at h
  rw [List.take_of_length_le (point_size z d).le,List.take_of_length_le n.le,
    Prod.mk.injEq,coords_delta,point_size] at h
  refine ⟨?_,h.1,h.2⟩
  have t := congrArg List.length h.2
  rw [List.length_map,Array.length_toList,(Algebra.count _).1,
    coords_size _ _ _ ((point_size z d).trans n.symm),n] at t
  exact t.trans hd.symm

end
end Packed674.Shared.PrivateGrid
