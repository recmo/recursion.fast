import OpeningTrace76FrontFixed
import OpeningTrace76SeedAssigned
import OpeningTrace76SwitchRoute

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

variable (vk : Digest) (x : Lvm6.Hdr) (flag : Lvm6.V.flagB = true)
    (t : Public.Checked) (s : DynamicMatrix.Symbolic.Inputs) (small : Bool)
    (rounds : Events)

def allEvents : Events :=
  events vk x flag t s small (seedEvents (switchEvents vk t.val rounds))

theorem all_seeds : SeedFixed (allEvents vk x flag t s small rounds) :=
  seed_fixed vk t.val (gridSource vk x flag t s small) (switchEvents vk t.val rounds)

theorem all_switches (u : Assignment keys) (i : Fin (maskLimit u)) :
    SwitchBatch.Fixed vk t.val (points u)
      (base (allEvents vk x flag t s small rounds) u i) :=
  switch_fixed vk t.val (gridSource vk x flag t s small) rounds u i

end
end Packed674.Opening76Domain
