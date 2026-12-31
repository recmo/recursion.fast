import Bridge76
import ColumnProjection

namespace Trial.Entry.Bridge
open Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters Lvm6.Subfield32.Fast Finset Packed674 Packed674.BEEP
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

-- A sparse linear form over tower limbs. Repeated addresses add.
abbrev Term := Nat × FE2

def coefficient (eq : Equation) (t : Term) : FE2 :=
  match route (t.1/4) with
  | none => 0
  | some i =>
    let d := eqAtFB [dualCoordinates.1,dualCoordinates.2.1] (t.1%4)
    sumFour (fun k => twist ((4-k)%4) t.2) eq.lambda dualCoordinates.2.2 * d *
      (eqAtFB eq.alphas.toList i * eq.poly.getD (i/4096) 0)

def project (eq : Equation) (ts : List Term) : FE2 :=
  ts.foldl (fun s t => s + coefficient eq t) 0

noncomputable section

def weight (ts : List Term) (i : Nat) (u : Fin 4) : E2 :=
  (ts.map fun t => if read i = some (t.1/4) ∧ u.val = t.1%4 then t.2.toE2 else 0).sum

def dense (eq : Equation) (ts : List Term) : E2 :=
  ∑ i ∈ range capacity, (∑ k : Fin 4, eq.lambda.toE2 ^ k.val *
    ∑ u : Fin 4, (twists k).symm (weight ts i u) * dual u) *
    (kernel eq.alphas.toList i * (eq.poly.getD (i/4096) 0).toE2)

theorem coefficient_eq (eq : Equation) (t : Term) :
    (coefficient eq t).toE2 = dense eq [t] := by
  let limb : Fin 4 := ⟨t.1%4,by omega⟩
  have hw (i : Nat) (u : Fin 4) : weight [t] i u =
      if route (t.1/4) = some i ∧ u = limb then t.2.toE2 else 0 := by
    simp [weight,route_iff,Fin.ext_iff,limb]
  unfold dense coefficient
  cases h : route (t.1/4) with
  | none => simp [hw,h]
  | some j =>
    rw [sum_eq_single j]
    · have inner (k : Fin 4) :
          (∑ u : Fin 4, (twists k).symm (weight [t] j u) * dual u) =
            (twists k).symm t.2.toE2 * dual limb := by
        rw [sum_eq_single limb]
        · simp [hw,h]
        · intro u _ ne; simp [hw,h,ne]
        · simp
      simp only [inner,FE2.fe2_mul_eq,sumFour_eq,eqAtFB_eq,toE2_eqAtF,
        ← Columns14.kernel_eq,twist_inverse]
      rw [← dual_spec limb,Finset.sum_mul]
      refine congrArg (fun x : E2 => x * (kernel eq.alphas.toList j * (eq.poly.getD (j/4096) 0).toE2)) ?_
      refine sum_congr rfl fun k _ => ?_
      rw [show limb.val = t.1%4 by rfl]
      ac_rfl
    · intro i _ ne
      simp [hw,h,Ne.symm ne]
    · intro hn
      exact False.elim (hn (mem_range.mpr (supported h).2.1))

theorem dense_cons (eq : Equation) (t : Term) (ts : List Term) :
    dense eq (t::ts) = dense eq [t] + dense eq ts := by
  have add (i : Nat) (u : Fin 4) :
      weight (t::ts) i u = weight [t] i u + weight ts i u := by simp [weight]
  simp only [dense,add,map_add,add_mul,mul_add,sum_add_distrib]

theorem project_eq (eq : Equation) (ts : List Term) :
    (project eq ts).toE2 = dense eq ts := by
  have go (xs : List Term) (s : FE2) :
      (xs.foldl (fun a t => a + coefficient eq t) s).toE2 = s.toE2 + dense eq xs := by
    induction xs generalizing s with
    | nil => simp [dense,weight]
    | cons t xs ih =>
      rw [List.foldl_cons,ih,FE2.toE2_add,coefficient_eq,dense_cons eq t xs,add_assoc]
  simpa [project] using go ts 0

end
end Trial.Entry.Bridge
