import Link76

namespace Trial.Entry.Bridge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset Packed674 Packed674.BEEP
open Packed674.Machine LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Basis
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def placed (ts : List Term) (a : Addr) :=
  weight ts (address.symm a).1.val (address.symm a).2

theorem placed_column (ts : List Term) (i : Idx) (k : Fin 4) :
    column (placed ts) i k = ∑ u : Fin 4, (twists k).symm (weight ts i.val u) * dual u := by
  simp only [column,placed,Equiv.symm_apply_apply]

theorem outside (ts : List Term) (i : Nat) (h : capacity ≤ i) (u : Fin 4) :
    weight ts i u = 0 := by
  have hr : read i = none := by simp [read, Nat.not_lt_of_le h]
  induction ts with
  | nil => simp [weight]
  | cons t ts ih => simp [weight,hr] at ih ⊢

theorem front_eq (eq : Equation) (ts : List Term) (a b c : Block)
    (len : eq.alphas.toList = a.alphas ++ b.alphas ++ c.alphas)
    (sz : eq.poly.size = 128) :
    (project eq ts).toE2 = frontWeight (placed ts) eq.lambda.toE2
      (fun x => laneProduct a.alphas x • baseView b c eq.poly) := by
  rw [project_eq,frontWeight_apply]
  simp only [lane_view,placed_column,← len]
  let term (i : Nat) := (∑ k : Fin 4, eq.lambda.toE2 ^ k.val *
    ∑ u : Fin 4, (twists k).symm (weight ts i u) * dual u) *
    (kernel eq.alphas.toList i * highE eq.poly (i/4096))
  change _ = ∑ i : Fin 524288, term i.val
  rw [Fin.sum_univ_eq_sum_range term]
  have sub : range capacity ⊆ range 524288 := range_mono (by decide)
  rw [← sum_subset sub (f := term) (by
    intro i _ hi
    have le : capacity ≤ i := Nat.le_of_not_gt (fun h => hi (mem_range.mpr h))
    simp [term,outside ts i le])]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  unfold capacity height at h
  have hp : i/4096 < eq.poly.size := by omega
  simp only [term,highE,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hp,
    Option.getD_some,getElem!_pos eq.poly (i/4096) hp]

-- Uncommitted pairs are zero. The bridge's bounds make the default
-- branch for out-of-range slots unreachable on every successful route.
def unpack (z : Idx → E2) (n : Nat) : K :=
  match route (n/4) with
  | none => 0
  | some i => if h : i < 524288 then limbs (z ⟨i,h⟩) ⟨n%4,by omega⟩ else 0

theorem unpack_low (z : Idx → E2) (n : Nat) : unpack z n ∈ Lvm6.Subfield32.low := by
  unfold unpack
  split
  · exact zero_mem _
  · split
    · exact limbs_low _ _
    · exact zero_mem _

theorem unpack_read (z : Idx → E2) (i : Idx) (u : Fin 4) (x : Nat)
    (h : read i.val = some x) :
    unpack z (4*x+u.val) = Packed674.decode z (address (i,u)) := by
  have hr := (route_iff _ _).mpr h
  have hu := u.isLt
  simp only [unpack,show (4*x+u.val)/4=x by omega,hr,dite_eq_left i.isLt,
    show (4*x+u.val)%4=u.val by omega,Packed674.decode,Equiv.symm_apply_apply]

theorem stack_single (z : Idx → E2) (t : Term) :
    stackValue z (placed [t]) = t.2.toE2 * ofK2 (unpack z t.1) := by
  let limb : Fin 4 := ⟨t.1%4,by omega⟩
  have hw (i : Idx) (u : Fin 4) :
      placed [t] (address (i,u)) =
        if route (t.1/4) = some i.val ∧ u = limb then t.2.toE2 else 0 := by
    simp [placed,weight,route_iff,Fin.ext_iff,limb]
  rw [stackValue,address_sum]
  cases h : route (t.1/4) with
  | none => simp [hw,h,unpack]
  | some j =>
    have hj : j < 524288 := lt_of_lt_of_le (supported h).2.1 (by decide)
    let dest : Idx := ⟨j,hj⟩
    rw [sum_eq_single dest]
    · rw [sum_eq_single limb]
      · simp [hw,h,unpack,dest,limb,hj,Packed674.decode]
      · intro u _ ne
        simp [hw,ne]
      · simp
    · intro i _ ne
      have diff : j ≠ i.val := fun e => ne (Fin.ext e.symm)
      simp [hw,h,diff]
    · simp

theorem stack_eq (z : Idx → E2) (ts : List Term) :
    stackValue z (placed ts) =
      (ts.map fun t => t.2.toE2 * ofK2 (unpack z t.1)).sum := by
  induction ts with
  | nil => simp [stackValue,placed,weight]
  | cons t ts ih =>
    have add (i : Addr) : placed (t::ts) i = placed [t] i + placed ts i := by
      simp [placed,weight]
    rw [List.map_cons,List.sum_cons,← stack_single,← ih]
    simp only [stackValue,add,add_mul,sum_add_distrib]

theorem batch_sound (T : Tup E2 4) (ts : List Term) (t : E2) (v : ByteArray) (r : E2)
    (safe : (fun _ => r) ∉ mixLoss T (placed ts) t v)
    (holds : firstBatch t v r = frontWeight (placed ts) r T) :
    t = (ts.map fun u => u.2.toE2 * ofK2 (unpack (stackPacked T) u.1)).sum := by
  rw [← stack_eq]
  by_contra ne
  apply safe
  rw [mixLoss,ite_eq_right ne]
  exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,holds⟩,rfl⟩

theorem link_front (rest : Capture.Project) (r : Capture.Result) (eq : Equation)
    (a b c : Block) (poly : Array FE2)
    (len : eq.alphas.toList = a.alphas ++ b.alphas ++ c.alphas)
    (low : eq.poly = poly.extract 0 128) (hp : 128 ≤ poly.size)
    (check : Capture.withLink rest r eq = eq.required) :
    (rest r eq).toE2 +
      projected a (frontWeight (placed (Capture.linkTerms r.link r.rho).toList) eq.lambda.toE2)
        (baseView b c poly) = eq.required.toE2 := by
  have size : eq.poly.size = 128 := by rw [low,Array.size_extract]; omega
  rw [← check,Capture.withLink,FE2.toE2_add,front_eq eq _ a b c len size,projected_expand]
  refine congrArg (fun y : E2 => (rest r eq).toE2 + y) ?_
  rw [frontWeight_apply,frontWeight_apply]
  refine sum_congr rfl fun i _ => ?_
  have hi : i.val/4096 < 128 := by have hi : i.val < 524288 := i.isLt; omega
  rw [lane_view,lane_view,low,extract_high _ hp _ hi]

end
end Trial.Entry.Bridge
