import Sponge76Input

namespace Trial.Entry.Capture
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Packed674.BEEP
open Trial.Entry.Bridge
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

namespace Sponge

def layerTerms (r : Row) (top : Bool) :=
  let start := if top then 0 else 1
  many 25 fun l =>
    let a := r.col.left.getD l 0
    let b := r.col.right.getD l 0
    let states := many (6-start) fun m =>
      times (r.col.seg.getD (m+start) 0) (stateTerms r (25*m+l) a b)
    let carry := if top then [] else
      times (r.col.seg.getD 0 0) (prevTerms r l a b ++
        if l < 17 then msgTerms r l a b ++ xTerms r l a b else [])
    states ++ carry

theorem layer_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow) (top : Bool)
    (len : eq.alphas.size = 12) :
    aggregate (Bridge.bank eq t).read (layerTerms (row p c) top) =
      layer (make eq t) (row p c) top := by
  let v := make eq t
  let r := row p c
  let start := if top then 0 else 1
  have st (l : Nat) (hl : l < 25) (a b : FE2) :
      aggregate (Bridge.bank eq t).read (many (6-start) fun m =>
        times (r.col.seg.getD (m+start) 0) (stateTerms r (25*m+l) a b)) =
      mix v a b * sumRangeFE2 (6-start) (fun m =>
        m2B (r.col.seg.getD (m+start) 0) ((state v r).read (25*m+l))) := by
    rw [aggregate_many,sumRangeFE2_eq,mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have := mem_range.mp hm
    unfold r v
    rw [aggregate_times,state_terms_eq _ _ _ _ _ _ _ (by omega) len,m2B_mul]
    ac_rfl
  have nil : aggregate (Bridge.bank eq t).read [] = 0 := rfl
  rw [layer_spec]
  simp only [laneSum,layerTerms,laneCoefficient_eq]
  rw [aggregate_many,sumRangeFE2_eq]
  refine sum_congr rfl fun l hl => ?_
  have h := mem_range.mp hl
  unfold r v start at st
  rw [aggregate_append,st l h,laneState_eq _ _ _ _ _ h,m2B_mul,mul_add]
  cases top
  · simp only [Bool.false_eq_true,↓reduceIte,aggregate_times,aggregate_append,
      prev_terms_eq _ _ _ _ _ _ _ h len,m2B_mul,mix]
    by_cases small : l < 17
    · simp only [small,ite_true,aggregate_append,msg_terms_eq _ _ _ _ _ _ _ small len,
        x_terms_eq _ _ _ _ _ _ _ small len,mix]
      ring
    · simp only [small,↓reduceIte,nil,add_zero]
      ring
  · simp only [↓reduceIte,nil,mix,m2B_mul,mul_zero]

def partTerms (e : EndpointPair) :=
  times e.scale (layerTerms e.bottom false ++ parentTerms76 e.bottom e.parentWeights ++
    times e.mu (layerTerms e.top true))

theorem part_eq (eq : Equation) (t : Nat) (e : EndpointPair)
    (bot : ∃ p c, e.bottom = row p c) (top : ∃ p c, e.top = row p c)
    (len : eq.alphas.size = 12) :
    aggregate (Bridge.bank eq t).read (partTerms e) = part (make eq t) e := by
  obtain ⟨p,c,h⟩ := bot
  obtain ⟨q,d,g⟩ := top
  simp only [partTerms,part,aggregate_times,aggregate_append,m2B_mul,h,g,
    layer_eq _ _ _ _ _ len,parent_eq _ _ _ _ len]

theorem endpoints_rows (r : Result) (k : Nat) :
    let e := (endpoints r).read k
    (∃ p c, e.bottom = row p c) ∧ (∃ p c, e.top = row p c) := by
  simp only [endpoints,endpointsWith,Array.getElem_ofFn]
  exact ⟨⟨_,_,rfl⟩,⟨_,_,rfl⟩⟩

end Sponge

def spongeTerms (r : Result) :=
  Sponge.many 32 fun k => Sponge.partTerms ((Sponge.endpoints r).read k)

theorem sponge_eq (r : Result) (eq : Equation) (len : eq.alphas.size = 12) :
    sponge r eq = Bridge.project eq (spongeTerms r) := by
  rw [← Bridge.fastProject_eq]
  simp only [sponge,fastProject,FaceTwist.applyTwist_eq]
  refine congrArg (fun f => sumFour f eq.lambda dualCoordinates.2.2) (funext fun t => ?_)
  rw [spongeTerms,Sponge.aggregate_many,sumRangeFE2_eq]
  refine congrArg (twist ((4-t)%4)) (sum_congr rfl fun k _ => ?_)
  exact (Sponge.part_eq _ _ _ (Sponge.endpoints_rows r k).1 (Sponge.endpoints_rows r k).2 len).symm

end
end Trial.Entry.Capture
