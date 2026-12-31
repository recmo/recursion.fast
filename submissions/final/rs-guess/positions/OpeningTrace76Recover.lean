import OpeningTrace76Select

-- A common conclusion for the initial and subsequent layers. In every
-- sampled batch the uniquely selected polynomial has at most four errors.
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset Polynomial
open Packed674 Columns14.Reader Packed674.Wire Packed674.BEEP Machine Machine.Future ProbePath
open Domain Adaptive.DensePruning Packed674.Layer
open Machine.Charts (domain)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 7000

def First.projected (b : First) (W : BEEP.Weight) : PolyWeight :=
  (foldFn (foldFn (foldFn (foldFn W b.first.a.toE2) b.second.a.toE2) b.third.a.toE2)
    b.last.a.toE2).comp constantTuple

theorem First.projected_expand (b : First) (W : BEEP.Weight) (T : E2[X]) :
    b.projected W T = W (fun v => laneProduct (alphas b.challenges) v • T) := by
  simp only [First.projected,LinearMap.comp_apply,constantTuple,LinearMap.coe_mk,AddHom.coe_mk,
    fold_weight_expand]
  apply congrArg W
  funext v
  rw [show alphas b.challenges = [b.first.a,b.second.a,b.third.a,b.last.a] by simp [alphas,First.challenges,Round.pairFE]]
  rw [lane_product_cons,lane_product_cons,lane_product_cons,lane_product_cons]
  simp [laneProduct,mul_smul]

variable {n : Nat} (x : Fin n → Word) (data : Fin n → ByteArray) (W : BEEP.Weight)
    (claim : E2) {L : Log} {S : Finset (Fin n)} {a : Pairs} {P : E2[X]} {cur : PartialOpening}

namespace First

def issued (L : Log) (p : Plan) (b : First) (R : Finset (Fin n)) :=
  let s := initial x data 69000 W claim b.first.data.cs R
  let D := domain x
  let A := 69000 + 2
  let t := after D 24837 (A+1) s b.first
  let u := after D 24837 (A+2) t b.second
  let v := after D 24837 (A+3) u b.third
  b.seed.Assigned L p (Opening.seedPrice .first) (joint D A s (candidates x 24837 69000 data)) ∧
  b.first.segment.Assigned L p (priceAt .first 0) (loss0 D 24837 A s b.first.data) ∧
  b.second.segment.Assigned L p (priceAt .first 1) (loss1 D 24837 A t b.second.data) ∧
  b.third.segment.Assigned L p (priceAt .first 2) (loss2 D 24837 A u b.third.data) ∧
  b.last.segment.Assigned L p (priceAt .first 3) (loss3 D 24837 A v b.last.data)

theorem recover (b : First) (obs : b.logged L cur a)
    (clean : ¬FullBad L) (hr : ¬ Repeats 16 x) (large : 69000 + 21 ≤ S.card)
    (hd : P.natDegree ≤ 24837)
    (hit : ∀ j ∈ S, RowFold.result (x j) b.challenges (data j) = P.eval (embed (x j)))
    (holds : passes b.last.out (m := 0) (fun _ => P))
    (target : First.projected b W P = b.claim claim)
    (plan : Finset (Fin n) → Plan)
    (live : ∀ R ∈ Charts.choices x, (book (plan R) L).failed = false)
    (run : ∀ R ∈ Charts.choices x, issued x data W claim L (plan R) b R) :
    let T := select x data 24837 69000 b.first.data.cs
    DegLE 24837 T ∧ Candidate x data 69000 W claim b.first.data.cs T ∧ Matches x data S T := by
  have empty : ∅ ∈ Charts.choices x := by simp [Charts.choices]
  have clear := Segment.clear obs.1 clean (live _ empty) (run _ empty).1
  have read := obs.2.2.2.2.2.2.2
  refine recover_rows x data (a := b.challenges) hr large rfl hd hit read ?_ ?_
  · exact fun h => clear (mem_union_right _ ((window_mem _ _ _).mpr h))
  intro R hR enough
  let s := initial x data 69000 W claim b.first.data.cs R
  have issuedR := run R hR
  have assigned : scheduled (domain x) 24837 (69000+2) L (plan R) s b :=
    ⟨⟨_,fun _ m => mem_union_left _ m,issuedR.1⟩,issuedR.2⟩
  have inv := forward (domain x) 24837 (69000+2) s b obs clean (live _ hR) assigned
    (initial_safe x data _ _ _ _ _ R hR)
  have deg : DegLE 24837 (fun _ : Fin 0 → Bool => P) := fun _ => hd
  exact BEEP.close _ _ _ (finish (domain x) 24837 (69000+2) s b) b.last.out (fun _ => P)
    inv deg enough holds target

end First

namespace Later
variable (l : Stage)

def issued (L : Log) (p : Plan) (b : Block) (R : Finset (Fin n)) :=
  let s := initial x data (marks l) W claim b.first.data.cs R
  let D := domain x
  let A := (marks l) + 2
  let t := after D (degree l) (A+1) s b.first
  let u := after D (degree l) (A+2) t b.second
  let v := after D (degree l) (A+3) u b.third
  b.seed.Assigned L p (Opening.seedPrice (layer l)) (joint D A s (candidates x (degree l) (marks l) data) l) ∧
  b.first.segment.Assigned L p (priceAt (layer l) 0) (loss0 l D (degree l) A s b.first.data) ∧
  b.second.segment.Assigned L p (priceAt (layer l) 1) (loss1 l D (degree l) A t b.second.data) ∧
  b.third.segment.Assigned L p (priceAt (layer l) 2) (loss2 l D (degree l) A u b.third.data) ∧
  b.last.segment.Assigned L p (priceAt (layer l) 3) (loss3 l D (degree l) A v b.last.data)

theorem recover (b : Block) (obs : logged b L (layer l) cur a)
    (clean : ¬FullBad L) (hr : ¬ Repeats 16 x) (large : (marks l) + 21 ≤ S.card)
    (hd : P.natDegree ≤ (degree l))
    (hit : ∀ j ∈ S, RowFold.result (x j) b.challenges (data j) = P.eval (embed (x j)))
    (holds : passes b.last.out (m := 0) (fun _ => P))
    (target : BEEP.projected b W P = b.claim claim)
    (plan : Finset (Fin n) → Plan)
    (live : ∀ R ∈ Charts.choices x, (book (plan R) L).failed = false)
    (run : ∀ R ∈ Charts.choices x, issued x data W claim l L (plan R) b R) :
    let T := select x data (degree l) (marks l) b.first.data.cs
    DegLE (degree l) T ∧ Candidate x data (marks l) W claim b.first.data.cs T ∧ Matches x data S T := by
  have empty : ∅ ∈ Charts.choices x := by simp [Charts.choices]
  have clear := Segment.clear obs.1 clean (live _ empty) (run _ empty).1
  have read := obs.2.2.2.2.2.2.2
  refine recover_rows x data (a := b.challenges) hr large rfl hd hit read ?_ ?_
  · exact fun h => clear (mem_union_right _ ((window_mem _ _ _).mpr h))
  intro R hR enough
  let s := initial x data (marks l) W claim b.first.data.cs R
  have issuedR := run R hR
  have assigned : scheduled l (domain x) (degree l) ((marks l)+2) L (plan R) s b :=
    ⟨⟨_,fun _ m => mem_union_left _ m,issuedR.1⟩,issuedR.2⟩
  have inv := forward l (domain x) (degree l) ((marks l)+2) s b obs clean (live _ hR) assigned
    (initial_safe x data _ _ _ _ _ R hR)
  have deg : DegLE (degree l) (fun _ : Fin 0 → Bool => P) := fun _ => hd
  exact BEEP.close _ _ _ (finish (domain x) (degree l) ((marks l)+2) s b) b.last.out (fun _ => P)
    inv deg enough holds target

end Later

end
end Trial.Entry.Opening.Trace
