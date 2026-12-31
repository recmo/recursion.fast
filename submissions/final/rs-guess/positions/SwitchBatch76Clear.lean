import SwitchBatch76Post

-- Assign the one-field ordinary test at the actual group query. Freeze
-- the selected message at the index of its Merkle root.
namespace Trial.Entry.Opening.Trace.Route.SwitchBatch
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
attribute [local irreducible] gridSpan Columns14.Internal.schedule

attribute [local irreducible] message BEEP.projected First.projected Machine.frozenPrefix
  Public.allTerms FirstBatch.Fits input prior earlyPoly BEEP.switchEvent project

variable {L t : Log} {a w : Cursor} {l : Layer} {cs : Pairs} {s z : PartialOpening}
    {X : Coordinates} {d : Handoff} {vk : Digest} {template : DynamicMatrix.Template}
    {base : Dispatch} {W : Weight}

theorem posted_seed (e : Posted L t l X s z cs d a w) :
    Adds (t.drop 3) t 3 := by
  constructor
  · rw [List.length_drop,e.len,Nat.add_sub_cancel]
  · have eq := congrArg List.reverse (List.take_append_drop 3 t)
    rw [List.reverse_append] at eq
    exact ⟨_,eq⟩

theorem posted_poly (e : Posted L t l X s z cs d a w) (ne : l ≠ .last)
    (clean : ¬FullBad L) {i : Fin L.length} (root : L[i.val].2 = z.next.1)
    {pre tail : Log} (eq : L = (pre ++ [((groupSeg a w).query,w.st)]) ++ tail) :
    polynomials X l pre (t.drop 3) = earlyPoly X l (L.take (i.val+1)) z.next d.high := by
  have before := ((e.seed.slot.next (posted_seed e)).before e.hist clean eq root).1
  have frozen := FirstBatch.freeze clean root eq before
  simp only [polynomials,ite_eq_right (show ¬(l == .last) = true by simp [ne]),
    e.seed.slot.rootAt_eq,frozen,e.seed.samples,e.seed.highEq,Prod.mk.eta]

theorem test_eq {pre : Log} {cl : FirstBatch.Claim} {P : E2[X]}
    (e : Posted L t l X s z cs d a w)
    (fit : FirstBatch.Fits vk template pre (cut t (37+gridSpan)) cl)
    (pred : prior l X cl t = ⟨W,s.target,s.next.2⟩)
    (poly : polynomials X l pre (t.drop 3) = P) :
    (test vk template X l pre (groupSeg a w).query t).val =
      Machine.Test.fields (n := 0) (9+queries l) _
        (switch_count (project W cs P - d.claim.toE2) P d.all _ e.count) := by
  have ex : ∃ cl, FirstBatch.Fits vk template pre (cut t (37+gridSpan)) cl := ⟨cl,fit⟩
  have same := FirstBatch.Fits.unique ex.choose_spec fit
  subst cl
  rw [test,dite_eq_left ex,pred,poly,e.exact W]
  unfold priced loss exactInput
  rw [dite_eq_left (switch_count (project W cs P - d.claim.toE2) P d.all _ e.count)]
  rfl

theorem Posted.clear (e : Posted L t l X s z cs d a w) (ne : l ≠ .last)
    (ok : Safe X (polynomials X) base L) (fixed : Fixed vk template X base)
    {i : Fin L.length} (root : L[i.val].2 = z.next.1)
    (cl : FirstBatch.Claim)
    (ready : ∀ pre tail, L = (pre ++ [((groupSeg a w).query,w.st)]) ++ tail →
      FirstBatch.Fits vk template pre (cut t (37+gridSpan)) cl)
    (pred : prior l X cl t = ⟨W,s.target,s.next.2⟩) :
    d.clear (project W cs) (earlyPoly X l (L.take (i.val+1)) z.next d.high) := by
  let P := earlyPoly X l (L.take (i.val+1)) z.next d.high
  obtain ⟨observed,field⟩ := group_observed e.run
  rw [Handoff.clear,← field]
  refine Segment.clear observed ok.clean ok.live ?_
  refine History.fields (n := 0) (s := groupSeg a w) e.hist ok.clean
    (overlay X (polynomials X) base) _ _
    (switch_count (project W cs P - d.claim.toE2) P d.all _ e.count) ?_
  intro pre tail eq
  have he := test_eq e (ready _ _ eq) pred (posted_poly e ne ok.clean root eq)
  have size : ¬ (groupSeg a w).query.size ≤ 40 := by rw [e.size]; cases l <;> decide
  rw [overlay,ite_eq_right size,fixed _ _ _ _ ne e.len e.size,he]

theorem first_project (f : First) (W : Weight) : project W f.challenges = f.projected W := by unfold project First.projected; rfl
theorem mid_project (m : Block) (W : Weight) : project W m.challenges = BEEP.projected m W := by unfold project BEEP.projected; rfl

end
end Trial.Entry.Opening.Trace.Route.SwitchBatch
