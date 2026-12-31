import OpeningTrace76Live

namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Table Finset
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open _root_.Trial.Entry.Opening.Trace.Route
open Machine (Future)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
attribute [local irreducible] keys maskLimit

variable (u : Assignment keys) (l : Layer)

theorem slots (hr : ¬ Repeats 16 (points u l)) :
    Nonempty (↥(Machine.Charts.choices (points u l)) ↪ Fin (maskLimit u)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_coe,Fintype.card_fin]
  exact points_choices u l hr

def slot (R : Finset (Fin (sites l))) : Fin (maskLimit u) :=
  if h : ¬ Repeats 16 (points u l) ∧ R ∈ Machine.Charts.choices (points u l) then
    (slots u l h.1).some ⟨R,h.2⟩
  else primary u

def chart (i : Fin (maskLimit u)) : Finset (Fin (sites l)) :=
  if hr : ¬ Repeats 16 (points u l) then
    if h : ∃ R, (slots u l hr).some R = i then h.choose.val else ∅
  else ∅

theorem chart_slot (hr : ¬ Repeats 16 (points u l)) {R : Finset (Fin (sites l))}
    (mem : R ∈ Machine.Charts.choices (points u l)) : chart u l (slot u l R) = R := by
  let f := (slots u l hr).some
  have ex : ∃ S, f S = f ⟨R,mem⟩ := ⟨_,rfl⟩
  rw [chart,dite_eq_left hr,slot,dite_eq_left (And.intro hr mem),dite_eq_left ex]
  exact congrArg Subtype.val (f.injective ex.choose_spec)

def chartPlan (e : Events) (R : Finset (Fin (sites l))) : Future.Plan := plans e u (slot u l R)

theorem chart_live {e : Events} {L : Log} (h : Live e L u) (R : Finset (Fin (sites l))) :
    (Future.book (chartPlan u l e R) L).failed = false := h.active _

end
end Packed674.Opening76Domain
