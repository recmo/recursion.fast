import PackedBEEPGridDispatch
import PackedHistoryStack
import PackedBEEPSwitchPacket

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open PackedTable Table Chain
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

def packedPolicies (extra : Extras) : Policies := fun u i =>
  { feed := fun k => seedFeed (coordinates u k) (seedIndex k)
      (layerBase i k (![firstWeightAt, middleWeightAt u, lastWeightAt u] k))
    mix := ![firstMix (Chain.messageAt 0 (coordinates u 0)), laterMix u 0 1 firstWeightAt,
      laterMix u 1 2 (middleWeightAt u)]
    draw := drawPlan u extra
    grid := BEEP.Grid.dispatch u }

def primary (u : Assignment keys) : Fin (maskLimit u) :=
  ⟨0,by unfold maskLimit; split_ifs <;> decide⟩

theorem completed_points (L : Log) (u : Assignment keys) (k : Fin 3) :
    PointsOK (Table.complete L u) L k := by
  intro j z log
  exact (logged_coordinate (tree k) k (by fin_cases k <;> decide) L u j z log).symm

namespace Packet

structure Roots (a : Packet) (L : Log) where
  index : Fin 3 → Fin L.length
  first : RootEntry (tree 0) L a.initial.1 (index 0)
  middle : RootEntry (tree 1) L a.exec.a.1.1 (index 1)
  last : RootEntry (tree 2) L a.exec.b.1.1 (index 2)

def roots (a : Packet) := ![a.initial.1,a.exec.a.1.1,a.exec.b.1.1]
variable {L : Log} {a : Packet} {π : Proof} {u : Assignment keys}

def Roots.inputs (e : Roots a L) (u : Assignment keys) : Inputs :=
  ⟨coordinates u,fun k => rowsBefore L k ((e.index k).val+1) (a.roots k)⟩

def Roots.pre (e : Roots a L) (k : Fin 3) := L.take ((e.index k).val+1)

structure Paid (a : Packet) (L : Log) (π : Proof) (vk c : Digest)
    (u : Assignment keys) (extra : Extras) : Prop where
  valid : a.Valid L π
  live : ∀ i, LiveTranscript (book (policies (packedPolicies extra) u i)) L vk c π
  good : ∀ k, ¬MarkedFamily (coordinates u k) ∧ ¬Repeats 16 (coordinates u k)
  points : ∀ k, PointsOK u L k

end Packet
end
end Packed674.Machine
