import PackedPolicy
import PackedBindingRow
import PackedBEEPPureQuota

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

namespace Packet
variable {L : Log} {a : Packet} {π : Proof} {u : Assignment keys}
    {vk c : Digest} {extra : Extras}

structure Funded (L : Log) (k : Fin 3) (v : Wire.State) (b : Block) (W : Weight)
    (P : E2[X]) (req : Request) (pre : Log) (u : Assignment keys) (extra : Extras) : Prop where
  drawn : PositionsAssigned k L req (policies (packedPolicies extra) u (primary u)) pre v.1.1
    (coordinates u k) b.challenges P extra
  each : ∀ R ∈ Charts.choices (coordinates u k), ∃ i : Fin (maskLimit u),
    JointAssigned (coordinates u k) (pureData k pre v.1.1) L (policies (packedPolicies extra) u i)
      (initialLayer k (coordinates u k) (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs R) b

structure Bound (L : Log) (k : Fin 3) (root : Digest) (req : Request) (pre : Log)
    (extra : Extras) : Prop where
  small : (extra k (drawPrefix L req) root).card ≤ Future.slack (tree k)
  paths : ∀ {last : Digest} {ps : List Nat},
    Wire.Anchored L req.state →
    ((tree k).draw req.state req.nonce).runLog L = some (some (ps,last)) →
    ps.length = (tree k).draws → ∀ j : Position k, j.val ∈ ps → j.val ∉ extra k (drawPrefix L req) root →
    ∀ row, (tree k).Opened root L j.val row →
    (tree k).Opened root pre j.val row ∧ (tree k).Unambiguous pre root j.val

attribute [local irreducible] JointAssigned coordinates initialLayer BEEP.select
  PositionsAssigned Early.result

theorem Paid.last (h : Paid a L π vk c u extra) (e : Roots a L) :
    Funded L 2 a.exec.b a.exec.last (a.exec.finalWeight a.weight) (terminalPoly a.exec.poly)
      a.exec.request (e.pre 2) u extra := by
  refine ⟨h.valid.draw₂ (packedPolicies extra u (primary u)) (primary u) extra rfl e.last,?_⟩
  exact h.valid.last_posts (packedPolicies extra) e.last rfl (h.good 2).1 (h.good 2).2 (lastWeightAt u)
    (fun _ tr hist => h.valid.last_at tr (by decide) hist (h.points 0) (h.points 1)) (fun _ => rfl)

theorem Paid.middle (h : Paid a L π vk c u extra) (e : Roots a L) :
    Funded L 1 a.exec.a a.exec.middle.block (a.exec.middleWeight a.weight)
      (a.exec.middle.result 1 2 ((e.inputs u).message 2 a.exec.last))
      a.exec.middle.request (e.pre 1) u extra := by
  obtain ⟨_,_,folded⟩ := h.valid.run.last.fold
  rw [Inputs.message,folded.input]
  refine ⟨h.valid.draw₁ (packedPolicies extra u (primary u)) (primary u) extra rfl e.middle e.last rfl,?_⟩
  exact h.valid.middle_posts (packedPolicies extra) e.middle rfl (h.good 1).1 (h.good 1).2 (middleWeightAt u)
    (fun _ tr hist => h.valid.middle_at tr (by decide) hist (h.points 0)) (fun _ => rfl)

theorem Paid.first (h : Paid a L π vk c u extra) (e : Roots a L) :
    Funded L 0 a.start a.exec.first.block a.weight
      (a.exec.first.result 0 1 ((e.inputs u).message 1 a.exec.middle.block))
      a.exec.first.request (e.pre 0) u extra := by
  obtain ⟨_,_,folded,_⟩ := h.valid.run.middle.fold
  rw [Inputs.message,folded.input]
  refine ⟨h.valid.draw₀ (packedPolicies extra u (primary u)) (primary u) extra rfl e.first e.middle rfl,?_⟩
  exact h.valid.first_posts (packedPolicies extra) e.first rfl (h.good 0).1 (h.good 0).2 (fun _ => rfl)

end Packet
end
end Packed674.Machine
