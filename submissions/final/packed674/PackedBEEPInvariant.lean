import PackedFoldRow
import PackedChartList

-- Adapted from the #901 BEEP proofs (3d5149f), using the packed verifier sample.
namespace Lvm6.Balanced.Adaptive
abbrev Check := Packed674.Sample
open scoped NNReal
noncomputable def density {ι : Type} [Fintype ι] (s : Finset ι) : ℝ≥0 :=
  (s.card : ℝ≥0) / Fintype.card ι
end Lvm6.Balanced.Adaptive
namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m : Nat}

def axes : (m : Nat) → List FE2 → Fin m → E2
  | 0, _ => Fin.elim0
  | m+1, us => Fin.cons (us.headD 0).toE2 (axes m us.tail)

def passes (cs : List Check) (P : Tup E2 m) : Prop :=
  ∀ c ∈ cs, tensor c.z.toE2 (axes m c.weights) P = c.target.toE2

theorem passes_append (cs ds : List Check) (P : Tup E2 m) :
    passes (cs ++ ds) P ↔ passes cs P ∧ passes ds P := by
  simp only [passes,List.mem_append,or_imp,forall_and]

def updateOne (a b advice : FE2) (c : Check) : Check :=
  ⟨c.z,c.weights.tail,c.target + (a + b * c.z + c.weights.headD 0) * advice⟩

def advance (cs : List Check) (a b : FE2) (advice : Nat → FE2) : List Check :=
  cs.zipIdx.map fun ci => updateOne a b (advice ci.2) ci.1

abbrev LiveIndex (cs : List Check) := {ci : Check × Nat // ci ∈ cs.zipIdx}

def sampleAt (m : Nat) (cs : List Check) (advice : Nat → FE2) (j : LiveIndex cs) :
    Sample E2 (Fin m → Bool) :=
  let c := j.val.1
  live c.z.toE2 (c.weights.headD 0).toE2 c.target.toE2 (advice j.val.2).toE2 (axes m c.weights.tail)

theorem incoming_iff (cs : List Check) (advice : Nat → FE2) (P : Tup E2 (m+1)) :
    Incoming (sampleAt m cs advice) P ↔ passes cs P := by
  have eq : cs.zipIdx.map Prod.fst = cs := by simp
  constructor
  · intro h c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (eq.symm ▸ hc : c ∈ cs.zipIdx.map Prod.fst)
    simpa only [axes,tensor,Fin.tail_cons,Fin.cons_zero,LinearMap.add_apply,
      LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,smul_eq_mul,
      Valid,sampleAt,live] using h ⟨j,hj⟩
  · intro h j
    have hc : j.val.1 ∈ cs := by
      simpa only [eq] using List.mem_map_of_mem (f := Prod.fst) j.property
    simpa only [axes,tensor,Fin.tail_cons,Fin.cons_zero,LinearMap.add_apply,
      LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,smul_eq_mul,
      Valid,sampleAt,live] using h _ hc

theorem updated_iff (cs : List Check) (a b : FE2) (advice : Nat → FE2) (P : Tup E2 m) :
    Updated (sampleAt m cs advice) (a.toE2,b.toE2) P ↔ passes (advance cs a b advice) P := by
  constructor
  · intro h c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    simpa only [updateOne,FE2.toE2_add,FE2.fe2_mul_eq,sampleAt,live,CharTwo.sub_eq_add]
      using h ⟨j,hj⟩
  · intro h j
    have hc := h _ (List.mem_map_of_mem (f := fun ci : Check × Nat =>
      updateOne a b (advice ci.2) ci.1) j.property)
    simpa only [updateOne,FE2.toE2_add,FE2.fe2_mul_eq,sampleAt,live,CharTwo.sub_eq_add] using hc

end
end Lvm6.Balanced.Adaptive
namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m n : Nat} (dom : Fin n ↪ E2)

structure RoundData where
  cs : List Check
  advice : Nat → FE2
  u : E2
  v : E2
  x : E2
  y : E2

def RoundData.next (r : RoundData) (σ : E2) (t : E2 × E2) :=
  foldClaim σ t.1 t.2 r.u r.v r.x r.y

def invariant (Q : Wd E2 n m) (W : Tup E2 m →ₗ[E2] E2) (σ : E2) (A d : Nat)
    (B : Tup E2 m → Prop) (cs : List Check) : Prop :=
  TViol dom Q W σ A d (fun P => B P ∧ passes cs P)

def Escapes (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2)
    (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData) (t : E2 × E2) : Prop :=
  ¬ TViol dom (foldQ dom t.1 t.2 Q) (foldFn W t.1) (r.next σ t) A d
    (fun P => pullT dom Q A d t.1 t.2 B P ∧ Updated (sampleAt m r.cs r.advice) t P)

theorem step_good (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2)
    (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData) (a b : FE2)
    (h : ¬ Escapes dom Q W σ A d B r (a.toE2,b.toE2)) :
    invariant dom (foldQ dom a.toE2 b.toE2 Q) (foldFn W a.toE2)
      (r.next σ (a.toE2,b.toE2)) A d (pullT dom Q A d a.toE2 b.toE2 B)
      (advance r.cs a b r.advice) := by
  intro P hd ha hp
  exact (not_not.mp h) P hd ha ⟨hp.1,(updated_iff _ _ _ _ _).mpr hp.2⟩

theorem step_count (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2)
    (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData)
    (pairs : Finset (Tup E2 m × Tup E2 m)) (exc : Finset (E2 × E2))
    (near : ∀ p ∈ pairs, DegLE d (joinT p.1 p.2) ∧
      A-1 ≤ (agree dom (joinT p.1 p.2) Q).card)
    (lift : ∀ t ∉ exc, ∀ P : Tup E2 m, DegLE d P →
      A ≤ (agree dom P (foldQ dom t.1 t.2 Q)).card → Updated (sampleAt m r.cs r.advice) t P →
      ∃ p ∈ pairs, NearT dom Q d (agree dom P (foldQ dom t.1 t.2 Q)) (joinT p.1 p.2) ∧
        P = fun j => p.2 j + lin t.1 t.2 * p.1 j)
    (hv : invariant dom Q W σ (A-1) d B r.cs) :
    (univ.filter (Escapes dom Q W σ A d B r)).card ≤
      exc.card + pairs.card * (2 * Fintype.card E2) := by
  refine le_trans (card_le_card ?_) (descent dom Q W (sampleAt m r.cs r.advice) B σ r.u r.v r.x r.y A d pairs exc near lift ?_)
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩
  intro P hd ha hp
  exact hv P hd ha ⟨hp.1,(incoming_iff _ _ _).mp hp.2⟩

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open Lvm LeanVM.Parameters Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
variable {n : Nat} (dom : Fin n ↪ E2)

def roundLoss {m : Nat} (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2)
    (σ : E2) (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData) : Finset (E2 × E2) :=
  if invariant dom Q W σ (A-1) d B r.cs then univ.filter (Escapes dom Q W σ A d B r) else ∅

end
end Lvm6.Balanced.Adaptive
namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

abbrev Probe (m : Nat) := E2 × (Fin m → E2)
variable {m : Nat}

def probeValue (P : Tup E2 m) (t : Probe m) : E2 := tensor t.1 t.2 P
def tensorZeros (P : Tup E2 m) : Finset (Probe m) := univ.filter fun t => probeValue P t = 0

def halfLanes (P : Tup E2 (m+1)) (b : Bool) : Tup E2 m := fun v => P (Fin.cons b v)
def strip (t : Probe (m+1)) : Probe m := (t.1,Fin.tail t.2)

theorem strip_inj {x y : Probe (m+1)} (hs : strip x = strip y) (hh : x.2 0 = y.2 0) : x = y := by
  have hf := congrArg Prod.fst hs
  refine Prod.ext hf ?_
  funext i
  cases i using Fin.cases with
  | zero => exact hh
  | succ i => exact congrFun (congrArg Prod.snd hs) i

theorem probe_step (P : Tup E2 (m+1)) (t : Probe (m+1)) :
    probeValue P t = probeValue (halfLanes P true) (strip t) +
      t.2 0 * probeValue (halfLanes P false) (strip t) := by
  simp only [probeValue,tensor,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.coe_mk,
    AddHom.coe_mk,LinearMap.smul_apply,smul_eq_mul,strip]
  rfl

theorem zero_strip (P : Tup E2 (m+1)) (b : Bool) {x y : Probe (m+1)}
    (hx : probeValue P x = 0) (hy : probeValue P y = 0)
    (nz : probeValue (halfLanes P b) (strip x) ≠ 0) (hs : strip x = strip y) :
    x = y := by
  rw [probe_step] at hx hy
  rw [← hs] at hy
  have hn : probeValue (halfLanes P false) (strip x) ≠ 0 := by
    intro e
    rw [e,mul_zero,add_zero] at hx
    cases b
    · exact nz e
    · exact nz hx
  exact strip_inj hs (mul_right_cancel₀ hn (add_left_cancel (hx.trans hy.symm)))

theorem strip_count (P : Tup E2 (m+1)) (b : Bool) :
    (tensorZeros P).card ≤ (tensorZeros (halfLanes P b)).card * Fintype.card E2 +
      Fintype.card (Probe m) := by
  let Z := tensorZeros P
  let B := tensorZeros (halfLanes P b)
  rw [← card_filter_add_card_filter_not (s := Z) (fun x => strip x ∈ B)]
  refine Nat.add_le_add ?_ ?_
  · rw [← card_univ (α := E2),← card_product]
    refine card_le_card_of_injOn (fun x => (strip x,x.2 0)) ?_ ?_
    · exact fun x hx => mem_product.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩
    · intro x _ y _ he
      exact strip_inj (congrArg Prod.fst he) (congrArg Prod.snd he)
  · rw [← card_univ]
    refine card_le_card_of_injOn strip (fun i _ => mem_univ _) ?_
    intro x hx y hy hs
    obtain ⟨zx,bx⟩ := mem_filter.mp hx
    exact zero_strip P b (mem_filter.mp zx).2 (mem_filter.mp (mem_filter.mp hy).1).2
      (fun h => bx (mem_filter.mpr ⟨mem_univ _,h⟩)) hs

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m d : Nat}

theorem probe_card (m : Nat) : Fintype.card (Probe m) = Fintype.card E2 ^ (m+1) := by
  unfold Probe
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_succ']

theorem zeros_base (P : Tup E2 0) (nz : P Fin.elim0 ≠ 0) :
    (tensorZeros P).card ≤ (P Fin.elim0).natDegree := by
  let e : Probe 0 ↪ E2 :=
    ⟨Prod.fst, fun _ _ he => Prod.ext he (Subsingleton.elim _ _)⟩
  apply card_filter_eval_eq_zero_le e nz
  intro t ht
  exact (mem_filter.mp ht).2

theorem tensor_bound (P : Tup E2 m) (deg : DegLE d P) (nz : P ≠ 0) :
    (tensorZeros P).card ≤ (d+m) * Fintype.card E2 ^ m := by
  induction m with
  | zero =>
    have ne : P Fin.elim0 ≠ 0 := by
      intro h
      apply nz
      funext i
      rw [Subsingleton.elim i Fin.elim0]
      exact h
    simpa using (zeros_base P ne).trans (deg _)
  | succ m ih =>
    obtain ⟨v,hv⟩ : ∃ v, P v ≠ 0 := by
      by_contra! h
      exact nz (funext h)
    have ne : halfLanes P (v 0) ≠ 0 := by
      intro h
      have hh := congrFun h (Fin.tail v)
      simp only [halfLanes,Fin.cons_self_tail,Pi.zero_apply] at hh
      exact hv hh
    have prev := ih _ (fun j => deg (Fin.cons (v 0) j)) ne
    refine le_trans (strip_count P (v 0)) ((Nat.add_le_add_right (Nat.mul_le_mul_right _ prev) _).trans ?_)
    rw [probe_card,pow_succ]
    exact le_of_eq (by ring)

def collisionsAt (P Q : Tup E2 m) : Finset (Probe m) :=
  univ.filter fun t => probeValue P t = probeValue Q t

theorem collision_bound (P Q : Tup E2 m) (dp : DegLE d P) (dq : DegLE d Q) (ne : P ≠ Q) :
    (collisionsAt P Q).card ≤ (d+m) * Fintype.card E2 ^ m := by
  have deg : DegLE d (P-Q) := fun i =>
    (natDegree_sub_le (P i) (Q i)).trans (max_le (dp i) (dq i))
  refine le_trans (card_le_card ?_) (tensor_bound _ deg (sub_ne_zero.mpr ne))
  intro t ht
  exact mem_filter.mpr ⟨mem_univ _,by rw [probeValue,map_sub]; exact sub_eq_zero.mpr (mem_filter.mp ht).2⟩

end
end Lvm6.Balanced.Adaptive
