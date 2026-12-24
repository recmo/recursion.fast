import PackedHistoryWeight
import PackedBEEPFrozen
import PackedExtCandidate

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Adaptive.DensePruning PackedTable Table BEEP LeanVM.Parameters Chain Layer
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

variable {L t pre tail : Log} {π v : Proof} {c : Digest} {q : ByteArray} {k : Fin 3}

theorem History.on_append (h : History pre q t) (eq : L = pre ++ tail) : History L q t := by
  subst L
  induction h with
  | start mem ver cap => exact .start (List.mem_append_left _ mem) ver cap
  | next _ mem cap ih => exact .next ih (List.mem_append_left _ mem) cap

variable {u : Assignment keys} {r : Nat} {root : Digest} {j : Fin L.length}

theorem layerBase_eq (hr : ¬Repeats 16 (coordinates u k)) (R : ↥(Charts.choices (coordinates u k)))
    (f : Log → Weight × E2) (W : Weight) (claim : E2) (cs : List Packed674.Sample)
    (data : dataAt pre t k = rowsBefore L k r root) (value : f t = (W,claim))
    (reads : (samplesAt t (seedIndex k)).toList = cs) :
    layerBase ((mask_slot k hr).some R) k f pre q t =
      initialLayer k (coordinates u k) (rowsBefore L k r root) W claim cs R.val := by
  simp only [layerBase,dite_eq_left hr,chartAt_slot,data,value,reads]

theorem post_layer {seedCur endSeed cur last : Wire.Cursor} {b : Block}
    {init : Digest × Array Packed674.Sample} (clean : ¬FullBad L)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (hv : 18264 ≤ v.size) (seed : Seeded L k init seedCur endSeed) (pin : b.seed.query = Wire.seedQuery seedCur)
    (seedAt : At L v (seedIndex k+30) endSeed.st)
    (foldAt : At L v (blockIndex k) cur.st) (empty : cur.pending = .empty)
    (layout : b.Layout L cur last init.2)
    (hm : ¬MarkedFamily (coordinates u k)) (hr : ¬Repeats 16 (coordinates u k))
    (entry : RootEntry (tree k) L init.1 j) (cut : r = j.val+1)
    (f : Log → Weight × E2) (W : Weight) (claim : E2)
    (value : ∀ t, Trail L v t (blockIndex k) cur.st →
      History L b.first.segment.query t → f t = (W,claim))
    (reads : ∀ t, Trail L v t (blockIndex k) cur.st →
      (samplesAt t (seedIndex k)).toList = b.first.data.cs)
    (p : Policies)
    (feed : ∀ i, (p u i).feed k = seedFeed (coordinates u k) (seedIndex k) (layerBase i k f)) :
    ∀ R ∈ Charts.choices (coordinates u k), ∃ i : Fin (maskLimit u),
      JointAssigned (coordinates u k) (rowsBefore L k r init.1) L (policies p u i)
        (initialLayer k (coordinates u k) (rowsBefore L k r init.1) W claim b.first.data.cs R) b := by
  intro R hR
  let i := (mask_slot k hr).some ⟨R,hR⟩
  obtain ⟨seg,_,query,_,fin,_⟩ := seed_capture seed.source.1 seed.source.2
  have a : At L v (seedIndex k+1) (seg.draw 0) := at_draw clean fin seedAt 0
  obtain ⟨z,prev,mem⟩ := a.prev
  rw [Finish] at fin
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have same := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem fin.1 rfl)
  change Chain.target v (seedIndex k) z = seg.query at same
  obtain ⟨t,hist,tr⟩ := At.trail (p := seedIndex k) (s := z) (L := L) (v := v)
    ⟨a.unique,by fin_cases k <;> decide,prev⟩ ver
  rw [same,query,← pin] at hist
  have high : seedIndex k+30 ≤ blockIndex k := by fin_cases k <;> decide
  refine ⟨i,?_,?_⟩
  · rw [Wire.seed_root seed.source.1] at entry
    have hz := planned_joint_seed u clean (Wire.seed_logged seed.source.1).1
      (by rw [pin,← query,← same]; exact Packet.target_separate hv (by fin_cases k <;> decide) _) pin hist entry cut hm hr
      ⟨R,hR⟩ ((p u i).issue i) (fun pre => (p u i).hit i (.seed k) pre _ _ tr.len)
    rw [← Wire.seed_root seed.source.1] at hz
    exact hz
  · refine (p u i).rounds i clean foldAt ver empty layout _ _ (feed i) reads ?_
    intro z trail pre tail eq prior
    exact layerBase_eq hr ⟨R,hR⟩ f W claim _ (trail.dataAt clean high seed seedAt eq prior entry cut)
      (value z trail (prior.on_append eq)) (reads z trail)
end
end Packed674.Machine

