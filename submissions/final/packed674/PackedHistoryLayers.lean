import PackedHistoryPost

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Adaptive.DensePruning PackedTable Table BEEP LeanVM.Parameters Chain Layer
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace Packet
variable {L : Log} {π : Proof} {a : Packet} {u : Assignment keys}
    {c : Digest} {r : Nat} {j : Fin L.length}

attribute [local irreducible] JointAssigned rowsBefore coordinates initialLayer BEEP.select

theorem Valid.first_posts (h : a.Valid L π) (p : Policies)
    (entry : RootEntry (tree 0) L a.initial.1 j) (cut : r = j.val+1)
    (hm : ¬MarkedFamily (coordinates u 0)) (hr : ¬Repeats 16 (coordinates u 0))
    (feed : ∀ i, (p u i).feed 0 =
      seedFeed (coordinates u 0) (seedIndex 0) (layerBase i 0 firstWeightAt)) :
    ∀ R ∈ Charts.choices (coordinates u 0), ∃ i : Fin (maskLimit u),
      JointAssigned (coordinates u 0) (rowsBefore L 0 r a.initial.1) L (policies p u i)
        (initialLayer 0 (coordinates u 0) (rowsBefore L 0 r a.initial.1) a.weight a.start.2.1.toE2
          a.exec.first.block.first.data.cs R) a.exec.first.block := by
  obtain ⟨_,_,folded,_⟩ := h.run.first.fold
  refine post_layer (k := 0) h.clean h.ver (h.view.size.symm ▸ h.view.hp) h.seeded h.pin h.before
    h.hist.first.state (Wire.group_ok h.run.mix).2.2.2.2.2.2 folded.layout hm hr entry cut
    firstWeightAt _ _ (fun t tr hist => h.weight_at tr (by decide) hist) ?_ p feed
  intro t tr
  rw [folded.input]
  exact congrArg Array.toList (tr.first_samples h.clean h.view (by decide) h.seeded h.before h.pending)

theorem Valid.middle_posts (h : a.Valid L π) (p : Policies)
    (entry : RootEntry (tree 1) L a.exec.a.1.1 j) (cut : r = j.val+1)
    (hm : ¬MarkedFamily (coordinates u 1)) (hr : ¬Repeats 16 (coordinates u 1))
    (f : Log → Weight × E2)
    (value : ∀ t, Trail L (a.tape π) t (blockIndex 1) a.exec.i.st →
      History L a.exec.middle.block.first.segment.query t → f t = ((a.exec.middleWeight a.weight),a.exec.a.2.1.toE2))
    (feed : ∀ i, (p u i).feed 1 =
      seedFeed (coordinates u 1) (seedIndex 1) (layerBase i 1 f)) :
    ∀ R ∈ Charts.choices (coordinates u 1), ∃ i : Fin (maskLimit u),
      JointAssigned (coordinates u 1) (rowsBefore L 1 r a.exec.a.1.1) L (policies p u i)
        (initialLayer 1 (coordinates u 1) (rowsBefore L 1 r a.exec.a.1.1) (a.exec.middleWeight a.weight) a.exec.a.2.1.toE2
          a.exec.middle.block.first.data.cs R) a.exec.middle.block := by
  obtain ⟨_,_,folded,_⟩ := h.run.middle.fold
  obtain ⟨_,_,_,_,seed,pin⟩ := h.run.middleSeed
  refine post_layer (k := 1) h.clean h.ver (h.view.size.symm ▸ h.view.hp) seed pin h.hist.left.beforeDraw
    h.hist.middle.state (Wire.group_ok h.run.first.group).2.2.2.2.2.2 folded.layout hm hr entry cut
    f _ _ value ?_ p feed
  intro t tr
  rw [folded.input]
  exact congrArg Array.toList (tr.after_seed (p := seedIndex 1) h.clean (by decide)
    h.run.middleSeed h.run.first.auth h.hist.left.beforeDraw h.hist.left.draw)

theorem Valid.last_posts (h : a.Valid L π) (p : Policies)
    (entry : RootEntry (tree 2) L a.exec.b.1.1 j) (cut : r = j.val+1)
    (hm : ¬MarkedFamily (coordinates u 2)) (hr : ¬Repeats 16 (coordinates u 2))
    (f : Log → Weight × E2)
    (value : ∀ t, Trail L (a.tape π) t (blockIndex 2) a.exec.j.st →
      History L a.exec.last.first.segment.query t → f t = ((a.exec.finalWeight a.weight),a.exec.b.2.1.toE2))
    (feed : ∀ i, (p u i).feed 2 =
      seedFeed (coordinates u 2) (seedIndex 2) (layerBase i 2 f)) :
    ∀ R ∈ Charts.choices (coordinates u 2), ∃ i : Fin (maskLimit u),
      JointAssigned (coordinates u 2) (rowsBefore L 2 r a.exec.b.1.1) L (policies p u i)
        (initialLayer 2 (coordinates u 2) (rowsBefore L 2 r a.exec.b.1.1) (a.exec.finalWeight a.weight) a.exec.b.2.1.toE2
          a.exec.last.first.data.cs R) a.exec.last := by
  obtain ⟨_,_,folded⟩ := h.run.last.fold
  obtain ⟨_,_,_,_,seed,pin⟩ := h.run.lastSeed
  refine post_layer (k := 2) h.clean h.ver (h.view.size.symm ▸ h.view.hp) seed pin h.hist.right.beforeDraw
    h.hist.last.state (Wire.group_ok h.run.middle.group).2.2.2.2.2.2 folded.layout hm hr entry cut
    f _ _ value ?_ p feed
  intro t tr
  rw [folded.input]
  exact congrArg Array.toList (tr.after_seed (p := seedIndex 2) h.clean (by decide)
    h.run.lastSeed h.run.middle.auth h.hist.right.beforeDraw h.hist.right.draw)

end Packet
end
end Packed674.Machine
