import OpeningTrace76RoundIndex
import SwitchBatch76Decoded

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

open Opening76Domain
open Lvm6.Balanced.Table
open Machine.Charts (domain)
attribute [local irreducible] keys maskLimit FirstBatch.Fits SwitchBatch.decoded

def layerPulse (X : Coordinates) (l : Layer) (R : Finset (Fin (sites l)))
    (data : Fin (sites l) → ByteArray) (p : SwitchBatch.Prior) :
    ByteArray → Log → Fin 4 → Ordinary :=
  let cs := p.samples.toList
  let s := Domain.initial (X l) data (Draw.agreement l) p.W p.target.toE2 cs R
  let D := domain (X l)
  match l with
  | .first => firstPulse D 24837 (69000+2) (s,cs)
  | .middle => laterPulse D 1555 (6000+2) .middle (s,cs)
  | .last => laterPulse D 100 (590+2) .last (s,cs)

def tests (vk : Digest) (temp : DynamicMatrix.Template) : RoundTests := fun u i pre q t l j =>
  if found : ∃ cl, FirstBatch.Fits vk temp pre (SwitchBatch.cut t (37+gridSpan)) cl then
    let p := SwitchBatch.decoded l (points u) found.choose t
    let root := rootAt l t
    let data := Auth.data l (frozenPrefix pre root) root
    layerPulse (points u) l (chart u l i) data p q t j
  else skip

def scheduled (vk : Digest) (temp : DynamicMatrix.Template) (grid : GridSource) : Events :=
  frontEvents vk temp grid (seedEvents (switchEvents vk temp (roundEvents (tests vk temp))))

open _root_.Trial.Entry.Public
open _root_.Trial.Entry
open SwitchBatch (Decoded clOf expected)

variable {L t : Log} {vk stmt st : Digest} {temp : Checked} {l : Layer} {u : Assignment keys}
    {d : Record76 L} {root : Digest} {a : Fin L.length}

theorem posted (grid : GridSource) (clean : ¬FullBad L)
    (dec : Decoded vk stmt temp d (points u) l t st)
    (seen : SeedSlot l t root) (rooted : Auth.RootEntry l L root a)
    (hr : ¬ Repeats 16 (points u l)) {R : Finset (Fin (sites l))}
    (mem : R ∈ Machine.Charts.choices (points u l)) :
    Posted L l t (issue (scheduled vk temp.val grid) u (Opening76Domain.slot u l R))
      (layerPulse (points u) l R (Auth.data l (L.take (a.val+1)) root) (expected stmt d l)) := by
  intro j h n q pre tail y add len hist large even log
  have fit := dec.fits add hist log
  have found : ∃ cl, FirstBatch.Fits vk temp.val pre (SwitchBatch.cut h (37+gridSpan)) cl :=
    ⟨clOf stmt d,fit⟩
  have unique := found.choose_spec.unique fit
  have ready := hist.prefix clean log
  rw [List.append_assoc] at log
  have slide := seen.next add
  have frozen := slide.frozen ready clean log rooted.atRoot
  unfold scheduled
  rw [round_fixed _ _ _ _ _ _ _ _ _ _ _ len large even]
  simp only [tests,dite_eq_left found,unique,slide.rootAt_eq,frozen,dec.prior add,chart_slot _ _ hr mem]

end
end Trial.Entry.Opening.Trace.Route
