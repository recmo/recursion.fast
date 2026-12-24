import PackedSites
import PackedFoldRow

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced
open Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

-- With all challenges fixed, each round increases the degree in the
-- unknown domain coordinate by at most one.
theorem folded_polynomial (j : Nat) (rs : List (Rnd E2))
    (p : (Fin (0+j) → Bool) → E2[X]) (k : Nat) (hp : ∀ i, (p i).natDegree ≤ k) :
    ∃ Q : E2[X], Q.natDegree ≤ k+j ∧ ∀ z,
      Q.eval z = foldRowE (m := 0) z j rs (fun u => (p u).eval z) lane0 := by
  induction j generalizing rs k with
  | zero => exact ⟨p lane0,hp _,fun _ => rfl⟩
  | succ j ih =>
    let r := rs.headD default
    let a := C r.α + C r.β * X
    let q := fun u : Fin (0+j) → Bool => p (Fin.cons true u) + a * p (Fin.cons false u)
    have hq : ∀ u, (q u).natDegree ≤ k+1 := by
      intro u
      have ha : a.natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_mul_le).trans ?_)) <;> simp
      exact (natDegree_add_le _ _).trans (max_le ((hp _).trans (by omega))
        (natDegree_mul_le.trans ((Nat.add_le_add ha (hp _)).trans (by omega))))
    obtain ⟨Q,hQ,ev⟩ := ih rs.tail q (k+1) hq
    refine ⟨Q,by omega,fun z => ?_⟩
    rw [ev,Whir.foldRowE]
    simp only [q,a,r,eval_add,eval_mul,eval_C,eval_X]

theorem row_polynomial (cs : Array (FE2 × FE2)) (hc : cs.size = 4) (row : ByteArray) :
    ∃ Q : E2[X], Q.natDegree ≤ 4 ∧ ∀ x : Word, Q.eval (embed x) = RowFold.result x cs row := by
  let vs := Array.ofFn fun i : Fin 16 => readE row (16*i.val)
  obtain ⟨Q,hQ,ev⟩ := folded_polynomial 4 (cs.toList.map roundOf)
    (fun u => C vs[bitsToNat u]!.toE2) 0 (by intro i; simp)
  refine ⟨Q,hQ,fun x => ?_⟩
  rw [ev,RowFold.result,row_eq,row_fold _ _ 4 (by simpa using hc) _ (by simp)]
  simp only [eval_C,vs]
  rfl

theorem row_agreement_bound (cs : Array (FE2 × FE2)) (hc : cs.size = 4)
    (P : E2[X]) (hn : 4 < P.natDegree) (row : ByteArray) :
    (univ.filter fun z : Fin (2^64) =>
      RowFold.result (BitVec.ofFin z) cs row = P.eval (embed (BitVec.ofFin z))).card ≤ P.natDegree := by
  obtain ⟨Q,hQ,ev⟩ := row_polynomial cs hc row
  let d : Fin (2^64) ↪ E2 := wordEquiv.symm.toEmbedding.trans embed
  have hnz : Q - P ≠ 0 := sub_ne_zero.mpr fun h => by rw [h] at hQ; omega
  refine (card_filter_eval_eq_zero_le d hnz _ ?_).trans ((natDegree_sub_le _ _).trans (max_le (by omega) le_rfl))
  intro i hi
  rw [eval_sub]
  exact sub_eq_zero.mpr ((ev _).trans (mem_filter.mp hi).2)

end
end Packed674.Machine
