import OpeningTrace76SeedRoute
import SwitchBatch76

namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Table Finset
open _root_.Trial.Entry _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open _root_.Trial.Entry.Opening.Trace.Route
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
attribute [local irreducible] keys maskLimit gridSpan seedAt SwitchBatch.test

def switchEvents (vk : Digest) (temp : DynamicMatrix.Template) (rest : Events) :
    Events := fun u i pre q t =>
  if t.length = drawIndex .first+3 then SwitchBatch.test vk temp (points u) .first pre q t
  else if t.length = drawIndex .middle+3 then SwitchBatch.test vk temp (points u) .middle pre q t
  else rest u i pre q t

theorem switch_fixed (vk : Digest) (temp : DynamicMatrix.Template) (grid : GridSource) (rest : Events)
    (u : Assignment keys) (i : Fin (maskLimit u)) :
    SwitchBatch.Fixed vk temp (points u)
      (base (frontEvents vk temp grid (seedEvents (switchEvents vk temp rest))) u i) := by
  intro l pre q t ne n size
  have large : 37+gridSpan < t.length := by
    rw [n]
    cases l <;> simp only [drawIndex,seedIndex,blockIndex] <;> omega
  have nd (k : Layer) : t.length ≠ seedIndex k := by
    rw [n]
    cases l <;> cases k <;> simp only [drawIndex,seedIndex,blockIndex] <;> omega
  have even : q.size % 8 = 0 := by omega
  rw [base,ite_eq_left (aligned even),frontEvents,ite_eq_right (by omega),
    ite_eq_right (by omega),seedEvents,ite_eq_right (nd .first),ite_eq_right (nd .middle),
    ite_eq_right (nd .last),switchEvents,n]
  cases l
  · rw [ite_eq_left rfl]
  · have h := order.1
    rw [ite_eq_right (by omega),ite_eq_left rfl]
  · contradiction

end
end Packed674.Opening76Domain
