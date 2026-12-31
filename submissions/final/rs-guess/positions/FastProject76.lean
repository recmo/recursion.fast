import FrontWeight76

namespace Trial.Entry.Bridge
open Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters Lvm6.Subfield32.Fast Finset Packed674 Packed674.BEEP
open Packed674.Unified.Terminal.Grid Tables
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

-- Materialize tables outside the fold, including for the 12-bit opening point.
def lookup (p : List FE2) : Built (Nat → FE2) :=
  if p.length ≤ 14 then
    let a := eqKernelAFB p
    let n := 2^p.length
    ⟨fun i => a.getD (i%n) 0⟩
  else ⟨eqAtFB p⟩

theorem lookup_eq (p : List FE2) : (lookup p).read = eqAtFB p := by
  funext i
  rw [lookup]
  split
  · dsimp only
    rw [eqKernelAFB_eq,eqKernelAF_getD,ite_eq_left (Nat.mod_lt _ (by positivity)),
      eqAtFB_eq,← eqAtF_mod]
  · rfl

-- Keep a concrete array at the closure boundary. The badge compiler can
-- otherwise move a single projected function under the final index argument.
def pairTables (p q : List FE2) :=
  #[p,q].map lookup

theorem pair_lo (p q : List FE2) : ((pairTables p q).getD 0 ⟨fun _ => 0⟩).read = eqAtFB p := by
  rw [pairTables,Array.getD_eq_getD_getElem?,Array.getElem?_map]
  exact lookup_eq p

theorem pair_hi (p q : List FE2) : ((pairTables p q).getD 1 ⟨fun _ => 0⟩).read = eqAtFB q := by
  rw [pairTables,Array.getD_eq_getD_getElem?,Array.getElem?_map]
  exact lookup_eq q

def bank (eq : Equation) (k : Nat) : Built (Nat → FE2) :=
  let cache := pairTables ([dualCoordinates.1,dualCoordinates.2.1].map (twist k))
    (eq.alphas.toList.map (twist k))
  let d := (cache.getD 0 ⟨fun _ => 0⟩).read
  let a := (cache.getD 1 ⟨fun _ => 0⟩).read
  let p := eq.poly.map (twist k)
  ⟨fun n => match route (n/4) with
    | none => 0
    | some i => m2B (d (n%4)) (m2B (a i) (p.getD (i/4096) 0))⟩

def contribution (eq : Equation) (n : Nat) :=
  match route (n/4) with
  | none => (0 : FE2)
  | some i => eqAtFB [dualCoordinates.1,dualCoordinates.2.1] (n%4) *
      (eqAtFB eq.alphas.toList i * eq.poly.getD (i/4096) 0)

theorem bank_eq (eq : Equation) (k : Fin 4) (n : Nat) :
    ((bank eq k.val).read n).toE2 = twists k (contribution eq n).toE2 := by
  simp only [bank,pair_lo,pair_hi,contribution]
  cases route (n/4) with
  | none => simp
  | some i =>
    simp only [m2B_mul,FE2.fe2_mul_eq,eqAtFB_eq,toE2_eqAtF,← Columns14.kernel_eq,
      kernel_twist,map_mul,Array.getD_eq_getD_getElem?,Array.getElem?_map]
    cases eq.poly[i/4096]? <;> simp [twist_spec]

def aggregate (f : Nat → FE2) (ts : List Term) : FE2 :=
  ts.foldl (fun s t => s + m2B t.2 (f t.1)) 0

def fastProject (eq : Equation) (ts : List Term) :=
  sumFour (fun k => twist ((4-k)%4) (aggregate (bank eq k).read ts))
    eq.lambda dualCoordinates.2.2

theorem aggregate_cons (f : Nat → FE2) (t : Term) (ts : List Term) :
    aggregate f (t::ts) = t.2 * f t.1 + aggregate f ts := by
  have go (xs : List Term) (s : FE2) :
      xs.foldl (fun u x => u + m2B x.2 (f x.1)) s = s + aggregate f xs := by
    induction xs generalizing s with
    | nil => simp [aggregate]
    | cons x xs ih =>
      unfold aggregate
      rw [List.foldl_cons,List.foldl_cons,ih,ih (0 + _),zero_add,add_assoc]
  unfold aggregate
  rw [List.foldl_cons,go,zero_add,m2B_mul]
  rfl

theorem fastProject_eq (eq : Equation) (ts : List Term) :
    fastProject eq ts = project eq ts := by
  apply FE2.toE2_injective
  rw [project_eq]
  induction ts with
  | nil => simp [fastProject,sumFour_eq,aggregate,twist_inverse,dense,weight]
  | cons t ts ih =>
    rw [dense_cons,← coefficient_eq,← ih]
    have hc : coefficient eq t =
        sumFour (fun k => twist ((4-k)%4) t.2) eq.lambda dualCoordinates.2.2 *
          contribution eq t.1 := by
      unfold coefficient contribution
      cases route (t.1/4) <;> simp [mul_assoc]
    simp only [hc,fastProject,aggregate_cons,sumFour_eq,twist_inverse,FE2.toE2_add,
      FE2.fe2_mul_eq,bank_eq,map_add,map_mul,RingEquiv.symm_apply_apply,
      mul_add,sum_add_distrib,sum_mul]
    simp only [mul_assoc]

end Trial.Entry.Bridge
