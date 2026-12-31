import OpeningTrace76Posted

namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open Opening76Domain (Ordinary fields)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
attribute [local irreducible] gridSpan Columns14.Internal.schedule

variable {L t : Log} {f : Dispatch} {n : Nat} {root : Digest}
    (D : Fin n ↪ E2) (d A : Nat) (s : State n 4)
attribute [local irreducible] First.after First.loss0 First.loss1 First.loss2 First.loss3
  Later.loss0 Later.loss1 Later.loss2 Later.loss3 roundData feed1 feed2 feed3

theorem first_assigned (b : First)
    (clean : ¬FullBad L) (placed : Placed L .first t root b.first b.second b.third b.last)
    (post : Posted L .first t f (firstPulse D d A (s,b.first.data.cs))) :
    let p := Machine.schedule (dispatch f)
    let v := First.after D d (A+1) s b.first
    let w := First.after D d (A+2) v b.second
    let z := First.after D d (A+3) w b.third
    b.first.segment.Assigned L p (priceAt .first 0) (First.loss0 D d A s b.first.data) ∧
    b.second.segment.Assigned L p (priceAt .first 1) (First.loss1 D d A v b.second.data) ∧
    b.third.segment.Assigned L p (priceAt .first 2) (First.loss2 D d A w b.third.data) ∧
    b.last.segment.Assigned L p (priceAt .first 3) (First.loss3 D d A z b.last.data) := by
  refine ⟨?_,?_,?_,?_⟩
  · refine posted_round (j := 0) clean post placed.p₀ (Adds.refl t) (placed.len) _ _ ?_
    simp only [firstPulse,roundData_eq _ placed.p₀]
    rfl
  · refine posted_round (j := 1) clean post placed.p₁ (added t b.first) (by simp only [extended,placed.len]; rfl) _ _ ?_
    simp only [firstPulse,read1 D d A s placed,roundData_eq _ placed.p₁]
    rfl
  · refine posted_round (j := 2) clean post placed.p₂ ((added t b.first).trans (added _ b.second)) (by simp only [extended,placed.len]; rfl) _ _ ?_
    simp only [firstPulse,read2 D d A s placed,roundData_eq _ placed.p₂]
    rfl
  · refine posted_round (j := 3) clean post placed.p₃ (((added t b.first).trans (added _ b.second)).trans (added _ b.third)) (by simp only [extended,placed.len]; rfl) _ _ ?_
    simp only [firstPulse,readFirst3 D d A s placed b.link₂,roundData_eq _ placed.p₃]
    rfl

theorem later_assigned (k : Later.Stage) (b : Block)
    (clean : ¬FullBad L) (placed : Placed L (Later.layer k) t root b.first b.second b.third b.last)
    (link : b.last.data.cs = b.third.out ++ [b.third.fresh (BEEP.pending (count (Later.layer k) 3-6) b.last.segment.query)])
    (post : Posted L (Later.layer k) t f (laterPulse D d A k (s,b.first.data.cs))) :
    let p := Machine.schedule (dispatch f)
    let v := First.after D d (A+1) s b.first
    let w := First.after D d (A+2) v b.second
    let z := First.after D d (A+3) w b.third
    b.first.segment.Assigned L p (priceAt (Later.layer k) 0) (Later.loss0 k D d A s b.first.data) ∧
    b.second.segment.Assigned L p (priceAt (Later.layer k) 1) (Later.loss1 k D d A v b.second.data) ∧
    b.third.segment.Assigned L p (priceAt (Later.layer k) 2) (Later.loss2 k D d A w b.third.data) ∧
    b.last.segment.Assigned L p (priceAt (Later.layer k) 3) (Later.loss3 k D d A z b.last.data) := by
  refine ⟨?_,?_,?_,?_⟩
  · refine posted_round (j := 0) clean post placed.p₀ (Adds.refl t) (placed.len) _ _ ?_
    simp only [laterPulse,roundData_eq _ placed.p₀]
    rfl
  · refine posted_round (j := 1) clean post placed.p₁ (added t b.first) (by simp only [extended,placed.len]; rfl) _ _ ?_
    simp only [laterPulse,read1 D d A s placed,roundData_eq _ placed.p₁]
    rfl
  · refine posted_round (j := 2) clean post placed.p₂ ((added t b.first).trans (added _ b.second)) (by simp only [extended,placed.len]; rfl) _ _ ?_
    simp only [laterPulse,read2 D d A s placed,roundData_eq _ placed.p₂]
    rfl
  · refine posted_round (j := 3) clean post placed.p₃ (((added t b.first).trans (added _ b.second)).trans (added _ b.third)) (by rw [extended,extended,extended,placed.len]; cases k <;> rfl) _ _ ?_
    simp only [laterPulse,readLater3 D d A s placed (by cases k <;> decide) link,roundData_eq _ placed.p₃]
    rfl

end
end Trial.Entry.Opening.Trace.Route
