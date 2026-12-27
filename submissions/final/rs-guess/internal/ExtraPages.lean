import ExtraLinear

namespace Packed674.Columns14.Internal.Extra
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset BEEP Machine
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

def pairAt (v : Nat → FE2) (a : Nat) : FE2 :=
  let word := fun a =>
    let i := 2*(393216+a)
    v i + FE2.ofK FK.x * v (i+1)
  word a + yUnit * word (a+1)

def run (e : Extra) (v : Nat → FE2) : FE2 :=
  let acc := e.terms.toList.foldl (fun z t => z + t.2 * pairAt v t.1) 0
  e.raw.toList.foldl (fun z t => z + t.2 * v t.1) acc

theorem fold_decode (f : Nat → FE2) (l : Nat → Form) (z : Nat → E2)
    (h : ∀ i, (f i).toE2 = l i z) (ts : List (Nat × FE2)) (init : FE2) :
    (ts.foldl (fun a t => a + t.2 * f t.1) init).toE2 =
      init.toE2 + ((ts.map (fun t => t.2.toE2 • l t.1)).sum : Form) z := by
  induction ts generalizing init with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,toE2_add',toE2_mul',h,add_assoc]

theorem run_decode (e : Extra) (v : Nat → FE2) :
    (e.run v).toE2 = e.linear (fun i => (v i).toE2) := by
  unfold run linear
  rw [fold_decode _ readLimb (fun i => (v i).toE2) (fun _ => rfl),
    fold_decode (pairAt v) readPair (fun i => (v i).toE2) _,toE2_zero',zero_add,LinearMap.add_apply]
  intro i
  simp only [pairAt,readPair,readWord,readLimb,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,toE2_add',toE2_mul',LinearMap.proj_apply]

def pages (e : Extra) (lo : List FE2) (p : Array FE2) :=
  e.run (fun i => eqAtFB lo i * p.getD (i/256) 0)

theorem project_def (e : Extra) (eq : Equation) :
    Internal.project e eq = BEEP.sumFour (fun k => twist ((4-k)%4)
      (e.pages ((lowPoint eq.alphas.toList).map (twist k))
        (routedPages eq.alphas.toList eq.poly k))) eq.lambda dualCoordinates.2.2 := by
  simp only [Internal.project,pages,run,Id.run,← Array.forIn_toList,
    List.forIn_pure_yield_eq_foldl,pure_bind]
  rfl

theorem expanded (e : Extra) (lo : List FE2) (p : Array FE2) (hp : p.size = 8192) :
    (e.pages lo p).toE2 =
      ∑ i ∈ range (2^21), cubeWeight e.claim i * kernel lo i * (p.getD (i/256) 0).toE2 := by
  rw [pages,run_decode]
  let v := fun i => (eqAtFB lo i * p.getD (i/256) 0).toE2
  have hr : v = restrict v := by
    funext j
    by_cases hj : j < 2^21
    · exact (ite_eq_left hj).symm
    · have h : p.size ≤ j/256 := by omega
      simp only [restrict,ite_eq_right hj,v,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none h,
        Option.getD_none,toE2_mul',toE2_zero',mul_zero]
  rw [show (fun i => (eqAtFB lo i * p.getD (i/256) 0).toE2) = restrict v from hr,apply_sum]
  simp only [v,toE2_mul',eqAtFB_eq,toE2_eqAtF,kernel_eq,mul_assoc]

theorem routed (e : Extra) (ws : List FE2) (len : ws.length = 12)
    (p : Array FE2) (k : Fin 4) :
    (e.pages ((lowPoint ws).map (twist k.val)) (routedPages ws p k.val)).toE2 =
      ∑ i ∈ range (2^21), cubeWeight (Columns14.physical e.claim) i *
        twists k (kernel (lowPoint ws) i * tailWeight ws p i) := by
  let f := fun i => cubeWeight e.claim i
  let g := fun i => twists k (kernel (lowPoint ws) i * tailWeight ws p i)
  have hl : (lowPoint ws).length = 8 := by simp [lowPoint,len]
  rw [expanded _ _ _ (by simp only [routedPages, Array.size_ofFn])]
  have hg : Supported (restore g) := fun i _ hn => by simp [restore,hn]
  refine Eq.trans ?_ ((dot (restore g) f hg).symm.trans ?_)
  · refine sum_congr rfl fun i hi => ?_
    rw [page_at ws p k i (mem_range.mp hi),kernel_twist]
    by_cases h : live i
    · have lo : Columns14.target i % 2^(lowPoint ws).length = i % 2^(lowPoint ws).length := by
        rw [hl,Columns14.target]; omega
      have ke : kernel (lowPoint ws) (Columns14.target i) = kernel (lowPoint ws) i := by
        rw [← kernel_mod _ (Columns14.target i),lo,kernel_mod]
      simp only [restore,ite_eq_left h,g,ke,map_mul,f]
      ring
    · simp [restore,h]
  · refine sum_congr rfl fun i hi => ?_
    rw [cubeWeight,physical_cube _ _ (mem_range.mp hi)]
    by_cases hu : used (i/1024)
    · obtain ⟨_,hs,he⟩ := source_spec (mem_range.mp hi) hu
      simp only [place,ite_eq_left hu,restore,ite_eq_left hs,he,f,g,cubeWeight,mul_comm]
    · simp [place,hu]

theorem project_eq (e : Extra) (eq : Equation)
    (len : eq.alphas.toList.length = 12) (size : 97 ≤ eq.poly.size) :
    Internal.project e eq = project14 e.claim eq := by
  apply FE2.toE2_injective
  let ws := eq.alphas.toList
  let cl := e.claim
  rw [project_def,project14,sumFour_eq,sumFour_eq]
  refine sum_congr rfl fun k _ => congrArg (_ * ·) ?_
  rw [component14_spec _ e.mle _ len _ size,twist_inverse]
  change dualCoordinates.2.2.toE2 * (twists k).symm
    (e.pages ((lowPoint ws).map (twist k.val)) (routedPages ws eq.poly k.val)).toE2 = _
  rw [routed e ws len eq.poly k,show (2:Nat)^21 = 2097152 by decide,← Fin.sum_univ_eq_sum_range,
    map_sum,mul_sum,← Columns14.layout.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [column,sum_mul,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [map_mul,RingEquiv.symm_apply_apply,mul_left_comm,routed_kernel ws len eq.poly i u,
    dualWord,Equiv.symm_apply_apply,← cubeWeight]
  by_cases lt : i.val/4096 < 97
  · have hi := lt.trans_le size
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hi,Option.getD_some,
        highE,getElem!_pos eq.poly (i.val/4096) hi]
    ring
  · have bound : i.val < 524288 := i.isLt
    have zero : cubeWeight (Columns14.physical cl) (Columns14.layout (i,u)).val = 0 := by
      rw [cubeWeight,physical_cube _ _ (Columns14.layout (i,u)).isLt]
      exact Columns14.padding (l:=i.val%16) (r:=i.val/16) (a:=u.val) _ (by omega : i.val%16 < 16) (by omega : i.val/16 < 32768) u.isLt (by omega)
    simp [cl] at zero
    simp [zero]

end Packed674.Columns14.Internal.Extra
