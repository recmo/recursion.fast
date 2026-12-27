import PrivateCapture

namespace Packed674.Columns14.Internal.Extra
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section

abbrev Form := (Nat → E2) →ₗ[E2] E2

def readLimb (i : Nat) : Form := LinearMap.proj i

def readWord (a : Nat) : Form :=
  let i := 2*(393216+a)
  readLimb i + (FE2.ofK FK.x).toE2 • readLimb (i+1)

def readPair (a : Nat) : Form := readWord a + yUnit.toE2 • readWord (a+1)

def linear (e : Extra) : Form :=
  (e.terms.toList.map (fun t => t.2.toE2 • readPair t.1)).sum +
  (e.raw.toList.map (fun t => t.2.toE2 • readLimb t.1)).sum

def indicator (i j : Nat) : E2 := if i = j then 1 else 0

def weight (e : Extra) (pt : List E2) :=
  ∑ i ∈ range (2^21), e.linear (indicator i) * eqAtF pt i

def claim (e : Extra) : FClaim :=
  ⟨fun p => FE2.ofE2 (e.weight (p.map FE2.toE2)),e.target⟩

-- Keep the 2^21-term weight opaque to the field round-trip proof.
private theorem decodeFn (f : List E2 → E2) (t : FE2) :
    (FClaim.mk (fun p => FE2.ofE2 (f (p.map FE2.toE2))) t).dec.1 = f := by
  funext p
  simp only [FClaim.dec,map_toE2_ofE2,FE2.toE2_ofE2]

theorem decoded (e : Extra) : e.claim.dec.1 = e.weight :=
  decodeFn e.weight e.target

theorem mle (e : Extra) : Ring.Claim.Mle 21 e.claim.dec := by
  apply (multiaffine_iff_mle _ _).mp
  apply IsMA.multiaffine
  rw [decoded]
  have ma (u : Finset Nat) : IsMA 21 (fun p => ∑ i ∈ u, e.linear (indicator i) * eqAtF p i) := by
    induction u using Finset.induction with
    | empty => simpa using isMA_const (0:E2) 21
    | insert i u hi ih =>
      simp only [sum_insert hi]
      exact ((isMA_eqAtF 21 i).smul _).add ih
  unfold weight
  exact ma (range (2^21))

theorem cube (e : Extra) (i : Nat) (hi : i < 2^21) :
    cubeWeight e.claim i = e.linear (indicator i) := by
  rw [cubeWeight,decoded,weight,Ty.boolPt_eq_bitsF,sum_eq_single_of_mem i (mem_range.mpr hi)]
  · rw [eqAtF_bitsF_lt hi hi,ite_eq_left rfl,mul_one]
  · intro j hj ne
    rw [eqAtF_bitsF_lt hi (mem_range.mp hj),ite_eq_right ne,mul_zero]

def restrict (v : Nat → E2) (j : Nat) := if j < 2^21 then v j else 0

theorem expand (n : Nat) (v : Nat → E2) :
    (fun j => if j < n then v j else 0) = ∑ i ∈ range n, v i • indicator i := by
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,indicator,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_range]

theorem expand_form (n : Nat) (l : Form) (w v : Nat → E2)
    (h : ∀ i, i < n → w i = l (indicator i)) :
    l (fun j => if j < n then v j else 0) = ∑ i ∈ range n, w i * v i := by
  rw [expand n v,map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_smul,smul_eq_mul,h i (mem_range.mp hi),mul_comm]

theorem apply_sum (e : Extra) (v : Nat → E2) :
    e.linear (restrict v) = ∑ i ∈ range (2^21), cubeWeight e.claim i * v i := by
  exact expand_form (2^21) e.linear (cubeWeight e.claim) v e.cube

theorem on_stack (e : Extra) (s : Stack) :
    sdef 21 e.claim.dec s =
      e.linear (restrict (fun i => algebraMap K E2 (s i))) - e.target.toE2 := by
  rw [apply_sum]
  exact congrArg (fun x : E2 => x - e.target.toE2)
    (Fin.sum_univ_eq_sum_range (fun i => cubeWeight e.claim i * algebraMap K E2 (s i)) (2^21))

end
end Packed674.Columns14.Internal.Extra
