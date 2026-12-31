import OpeningTrace76Staged

namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Packed674 Packed674.Wire LeanVM.Parameters Polynomial Finset
open _root_.Trial.Entry.Opening.Trace.Auth
open Machine (Dispatch Test schedule selectTest)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

abbrev Coordinates := (l : Layer) → Fin (sites l) → Word
abbrev DrawPoly := Layer → Log → Log → E2[X]

def drawTest (x : Coordinates) (poly : DrawPoly) (l : Layer) (pre t : Log) : Test :=
  let root := rootAt l t
  let data := Machine.frozenPrefix pre root
  test l pre ((matchedSites l data root (x l) (challenges l t) (poly l pre t)).image Fin.val)

def overlay (x : Coordinates) (poly : DrawPoly) (base : Dispatch) : Dispatch := fun pre q t =>
  if q.size ≤ 40 then
    if t.length = drawIndex .first then drawTest x poly .first pre t
    else if t.length = drawIndex .middle then drawTest x poly .middle pre t
    else if t.length = drawIndex .last then drawTest x poly .last pre t
    else base pre q t
  else base pre q t

def plan (x : Coordinates) (poly : DrawPoly) (base : Dispatch) :=
  schedule (dispatch (overlay x poly base))

variable {L t pre tail : Log} {l : Layer} {cs : Pairs} {c : Cursor} {root a : Digest}
    {x : Coordinates} {poly : DrawPoly} {base : Dispatch} {P : E2[X]} {j : Fin L.length}

theorem order : drawIndex .first < drawIndex .middle ∧ drawIndex .middle < drawIndex .last := by
  simp only [drawIndex,seedIndex,blockIndex]
  omega

theorem short (c : Cursor) : (request c).size ≤ 40 := by
  rw [request,ByteArray.size_append,
    show (digestBytes c.st).size = 32 from c.st.size_toArray,ByteArray.size_extract]
  omega

theorem overlay_hit (len : t.length = drawIndex l) :
    overlay x poly base pre (request c) t = drawTest x poly l pre t := by
  obtain ⟨f,m⟩ := order
  rw [overlay,ite_eq_left (short c),len]
  cases l
  · rw [ite_eq_left rfl]
  · rw [ite_eq_right (ne_of_gt f),ite_eq_left rfl]
  · rw [ite_eq_right (ne_of_gt (f.trans m)),ite_eq_right (ne_of_gt m),ite_eq_left rfl]

theorem DrawAt.assigned (h : DrawAt L l root cs c t) (clean : ¬FullBad L)
    (log : L = (pre ++ [(request c,a)]) ++ tail) (atRoot : L[j.val].2 = root)
    (fixed : poly l pre t = P) :
    j.val < pre.length ∧ roots l pre (request c) = root ∧
      (plan x poly base).issue pre (request c) =
        (test l pre ((matchedSites l (L.take (j.val+1)) root (x l) cs P).image Fin.val)).run := by
  obtain ⟨before,read⟩ := h.slot.before h.hist clean log atRoot
  have frozen := (root_prefix clean atRoot log before).1
  have issue := (h.hist.issued clean (overlay x poly base) log).2
  refine ⟨before,read,?_⟩
  change (selectTest _ _ _).run = _
  rw [issue,overlay_hit h.len,drawTest,h.slot.rootAt_eq,h.pairs,frozen,fixed]

structure Safe (x : Coordinates) (poly : DrawPoly) (base : Dispatch) (L : Log) : Prop where
  clean : ¬FullBad L
  safe : ¬Late.Bad L
  cap : L.length ≤ logCap
  cost : Opening76Ledger.bindingCost (Opening76Bank.retro roots) L < 1
  consistent : ∀ l, ∀ i : Fin (sites l), ∀ z, (l.point i.val).runLog L = some z → z = (x l i).toNat
  live : (Machine.Future.book (plan x poly base) L).failed = false

theorem DrawAt.bound (h : DrawAt L l root cs c t) (ok : Safe x poly base L)
    (atRoot : L[j.val].2 = root)
    (fixed : ∀ pre a tail, L = (pre ++ [(request c,a)]) ++ tail → poly l pre t = P) :
    Bound l L root cs (x l) P (j.val+1) c := by
  refine discharge ok.clean ok.safe ok.cap ok.cost (ok.consistent l) atRoot ?_
  intro a pre tail log _
  obtain ⟨before,read,issue⟩ := h.assigned (x := x) (base := base) ok.clean log atRoot (fixed _ _ _ log)
  exact ⟨before,read,_,issue,ok.live⟩

end
end Trial.Entry.Opening.Trace.Route
