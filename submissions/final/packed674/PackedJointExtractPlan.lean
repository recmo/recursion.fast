import PackedHiddenPlans
import PackedPaidOutput
import PackedPaidStack

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Whir4Ext Lvm6.Balanced Lvm6.Balanced.PackedTable Adaptive.DensePruning
open LeanVM.Parameters Polynomial Finset Table LatePoint
open Lvm.T Lvm.Nb Lvm6.CombinedCert
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 650000
attribute [local irreducible] keys PackedTable.projected Table.complete Plans.value risk policies packedPolicies

def jointPotential (extra : Chain.Extras) (additional : Log → ℝ≥0) (L : Log) : ℝ≥0 :=
  withDomain risk (Plans.value (policies (packedPolicies extra))) L +
    (if L = [] then 0 else 3 / 2^528) + additional L

def OpeningLaw (vk : Digest) (extra : Chain.Extras) (off : Log → Prop) (additional : Log → ℝ≥0) : Prop :=
  ∀ {L : Log} {c : Digest} {π : Proof} {a : Packet} (e : Packet.Roots a L) {book : Log → Ledger},
    additional L < 1 → ¬off L → LiveTranscript book L vk c π → a.Valid L π → Packet.Openings e extra

variable {vk c : Digest} {L : Log} {π : Proof} {extra : Chain.Extras}
    {off : Log → Prop} {additional : Log → ℝ≥0}

-- A first completion recovers the packet from the accepted transcript.
-- The packet fixes all three root prefixes. Choose a second completion
-- on which both the live plans and the hidden-coordinate bounds hold.
theorem joint_choice (opening : OpeningLaw vk extra off additional)
    (hl : L.length ≤ logCap) (hb : ¬ (BadOff L ∨ off L)) (hf : ¬ FullBad L)
    (hs : jointPotential extra additional L < 1)
    (hS : isS π = true) (hB : Cert.isB π = true) (flag : V.flagB = true)
    (guard : highGuard π = true) (front : Front.Accepted L vk c π) :
    ∃ (a : Packet) (e : Packet.Roots a L) (u : Assignment keys),
      Packet.Paid a L π vk c u extra ∧ Packet.Openings e extra ∧ Packet.Visible e u := by
  let p := policies (packedPolicies extra)
  have ne : L ≠ [] := by
    obtain ⟨_,_,_,_,_,_,_,_,hm,_⟩ := front.start
    intro he
    rw [he] at hm
    cases hm
  rw [jointPotential,withDomain,ite_eq_right ne,ite_eq_right ne] at hs
  have budget : Plans.value p L + risk L + 3 / 2^528 < 1 :=
    lt_of_le_of_lt (le_self_add) hs
  have other : additional L < 1 := lt_of_le_of_lt (le_add_self) hs
  have unique : (L.map Prod.fst).Nodup := of_not_not fun h => hf (.inl h)
  have certify (u : Assignment keys)
      (live : ∀ i, (Future.book (p (Table.complete L u) i) L).failed = false)
      (good : ∀ k, ¬ MarkedFamily (coordinates (Table.complete L u) k) ∧
        ¬ Repeats 16 (coordinates (Table.complete L u) k)) (i) :
      LiveTranscript (Future.book (p (Table.complete L u) i)) L vk c π :=
    ⟨hl,fun bad => hb (.inl bad),hf,unique,live i,front,⟨hS,hB,flag⟩,
      coordinates (Table.complete L u),fun k => (good k).2,fun k => (good k).1,
      fun l k hk => logged_coordinate l k hk L u,fun k => packed_list (good k).1 (good k).2⟩
  obtain ⟨u,live,good⟩ := all_plans p L (lt_of_le_of_lt le_self_add budget)
  have start := certify u live good (primary (Table.complete L u))
  obtain ⟨a,valid⟩ := start.packet
  obtain ⟨j₀,j₁,j₂,e₀,e₁,e₂⟩ := valid.root_entries
  let e : Packet.Roots a L := ⟨![j₀,j₁,j₂],e₀,e₁,e₂⟩
  have paths := opening e other (fun bad => hb (.inr bad)) start valid
  obtain ⟨v,vis,ok,gr⟩ := Packet.plans_visible e valid guard p budget
  exact ⟨a,e,Table.complete L v,⟨valid,certify v ok gr,gr,completed_points L v⟩,paths,vis⟩

end
end Packed674.Machine
