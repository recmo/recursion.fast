import OpeningTrace76Dispatch

namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Packed674 Packed674.Wire Columns14.Reader BEEP
open LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine (Dispatch frozenPrefix interleaved)
open Machine.Chain (samplesAt)
open _root_.Trial.Entry.Opening.Trace.Auth
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

def degree : Layer → Nat | .first => 24837 | .middle => 1555 | .last => 100

def index : Layer → Fin 3 | .first => 0 | .middle => 1 | .last => 2

def message (x : Coordinates) (l : Layer) (pre : Log) (root : Digest)
    (samples : Array Sample) : Tup E2 4 :=
  Domain.select (x l) (Auth.data l pre root) (degree l) (Draw.agreement l) samples.toList

def earlyPoly (x : Coordinates) (l : Layer) (pre : Log) (initial : Digest × Array Sample)
    (high : ByteArray) : E2[X] :=
  let k := nextLayer l
  let T := message x k pre initial.1 initial.2
  Columns14.full (if l == .first then 8 else 4) (interleaved (index k) T) (highFour high)

def polynomials (x : Coordinates) : DrawPoly := fun l pre t =>
  if l == .last then terminalPoly (terminalAt t)
  else
    let k := nextLayer l
    let root := rootAt k t
    earlyPoly x l (frozenPrefix pre root) (root,samplesAt t (seedIndex k)) (highAt k t)

variable {L t : Log} {l : Layer} {cs : Pairs} {c : Cursor} {root : Digest}
    {x : Coordinates} {base : Dispatch} {j i : Fin L.length} {high : ByteArray}
    {initial : Digest × Array Sample}

theorem DrawAt.root_entry {poly : Array FE2} {out : Nat × Array Sample} {w : Cursor}
    (h : DrawAt L l root cs c t) (auth : Openings L l root cs poly c out w)
    (clean : ¬FullBad L) : ∃ j, RootEntry l L root j := by
  obtain ⟨q,d,slot,_,win⟩ := h.slot.placed
  obtain ⟨a,ha,eq⟩ := List.mem_iff_getElem.mp (h.hist.sub _ slot.mem)
  obtain ⟨j,e,_⟩ := auth.root_entry (i := ⟨a,ha⟩) (by dsimp only; rw [eq]; exact win) clean
  exact ⟨j,e⟩

theorem DrawAt.early (h : DrawAt L l root cs c t) (ok : Safe x (polynomials x) base L)
    (ne : l ≠ .last) (atRoot : L[j.val].2 = root)
    (view : SeedView (nextLayer l) t high initial) (next : L[i.val].2 = initial.1) :
    Bound l L root cs (x l) (earlyPoly x l (L.take (i.val+1)) initial high) (j.val+1) c := by
  refine h.bound ok atRoot ?_
  intro pre a tail log
  have before := (view.slot.before h.hist ok.clean log next).1
  have frozen := (root_prefix ok.clean next log before).1
  simp only [polynomials,ite_eq_right (show ¬(l == .last) = true by simp [ne]),
    view.slot.rootAt_eq,frozen,view.samples,view.highEq,Prod.mk.eta]

theorem DrawAt.terminal {poly : Array FE2} (h : DrawAt L .last root cs c t)
    (ok : Safe x (polynomials x) base L) (atRoot : L[j.val].2 = root)
    (fixed : terminalAt t = poly) :
    Bound .last L root cs (x .last) (terminalPoly poly) (j.val+1) c := by
  refine h.bound ok atRoot ?_
  intro pre a tail log
  simp only [polynomials,beq_self_eq_true,ite_true,fixed]

end
end Trial.Entry.Opening.Trace.Route
