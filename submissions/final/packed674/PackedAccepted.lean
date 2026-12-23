import PackedLedger
import PackedLayerRun

namespace Packed674.Front
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
open Packed674.Machine
set_option maxRecDepth 5000
set_option maxHeartbeats 260000

theorem expand_size {pi front : ByteArray} (h : expand pi = some front) :
    front.size = logicalSize := by
  simp only [expand,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,v,_,_,guarded,he⟩ := h
  change some v.1 = some front at he
  cases he
  unfold guard at guarded
  split at guarded
  next ok => exact ok.2.2
  next => cases guarded

structure Accepted (L : Log) (vk c : Digest) (pi : Proof) : Prop where
  start : ∃ front a st u initial,
    expand pi = some front ∧ front.size = logicalSize ∧
    hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk c (front.extract 0 840) = true ∧
    (q0Q,a) ∈ L ∧ (digestBytes a ++ front.extract 0 840,st) ∈ L ∧
    Wire.Anchored L st ∧
    Wire.Success L (Wire.seed .first) {pi,st,k := packedSize} initial u ∧
    (afterSeed front u initial).runLog L = some true

theorem accepted {L : Log} {vk c : Digest} {pi : Proof}
    (h : (verify vk c pi).runLog L = some true) : Accepted L vk c pi := by
  unfold verify at h
  cases he : expand pi with
  | none => rw [he] at h; cases h
  | some front =>
    rw [he] at h
    dsimp only at h
    split at h
    next valid =>
      obtain ⟨a,ha,h₁⟩ := Layer.query_inv h
      obtain ⟨st,hst,h₂⟩ := Layer.query_inv h₁
      obtain ⟨⟨initial,u⟩,seed,rest⟩ := Wire.bind_inv h₂
      cases initial with
      | none => cases rest
      | some v =>
        have len := expand_size he
        have sz : 8 ≤ (front.extract 0 840).size := by simp [ByteArray.size_extract,len,logicalSize]
        obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
        exact ⟨front,a,st,u,v,he,len,valid,ha,hst,⟨_,chain_start hi sz valid,hst⟩,seed,rest⟩
    next => cases h
end Packed674.Front

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Whir4Ext Lvm6.Balanced Lvm6.Balanced.PackedTable Adaptive.DensePruning
open LeanVM.Parameters Polynomial Finset
open Lvm.T Lvm.Nb Lvm6.CombinedCert
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000
attribute [local irreducible] risk

-- The extraction argument can use the same domain completion at all
-- three levels. Its list bound is uniform over received words and lists.
structure LiveTranscript (book : Log → Ledger) (L : Log) (vk c : Digest) (pi : Proof) : Prop where
  cap : L.length ≤ logCap
  valid : ¬ BadOff L
  clean : ¬ FullBad L
  unique : (L.map Prod.fst).Nodup
  live : (book L).failed = false
  front : Front.Accepted L vk c pi
  bits : isS pi = true ∧ Cert.isB pi = true ∧ V.flagB = true
  domain : ∃ x : ∀ k, Position k → Word,
    (∀ k, ¬ Repeats 16 (x k)) ∧ (∀ k, ¬ MarkedFamily (x k)) ∧
    (∀ l : Layer, ∀ k : Fin 3, k.val = l.idx → ∀ i : Position k, ∀ v,
      (l.point i.val).runLog L = some v → (x k i).toNat = v) ∧
    ∀ k (rows : Position k → ByteArray) (C : Finset (Fin 16 → E2[X])),
      (∀ P ∈ C, LeanVM.Protocol.Whir.AffineCombiner.DegLE (Recovery.degree k) P ∧
        agreement k + 15 ≤ (matchesAt (x k) rows P).card) → C.card ≤ 2^listBits k

def Recovers (terminal : XIR) (book : Log → Ledger) (vk : Digest) : Prop :=
  ∀ L c pi, LiveTranscript book L vk c pi →
    ∃ w, Rel (accV succinct vk) c w ∧
      (InDomFinal c pi L →
        decodeWit (semXIR (extractorInput c pi L).toArray terminal
          (initStFinal (extractorInput c pi L))).o.toList = some w)

theorem Recovers.extract {terminal : XIR} {book : Log → Ledger} {vk : Digest}
    (h : Recovers terminal book vk) :
    TerminalExtraction terminal (withDomain risk (fun L => (book L).value)) vk := by
  intro L c pi hl hb hf hs hS hB flag hv
  have front := Front.accepted hv
  have ne : L ≠ [] := by
    obtain ⟨_,_,_,_,_,_,_,_,hm,_⟩ := front.start
    intro he
    rw [he] at hm
    cases hm
  rw [withDomain,ite_eq_right ne] at hs
  have hu : (L.map Prod.fst).Nodup := by
    by_contra e
    exact hf (.inl e)
  exact h L c pi ⟨hl,hb,hf,hu,(Ledger.live (lt_of_le_of_lt le_self_add hs)).1,
    front,⟨hS,hB,flag⟩,logged_lists (L := L) (lt_of_le_of_lt le_add_self hs)⟩

theorem certificate_of_ledger (setup : Fin 3 → XIR) (finish : XIR)
    (hs : ∀ i, SafeStage (setup i)) (ho : ∀ i, hasOut (setup i) = false)
    (hf : SafeStage finish) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (setup 0) + sizeIR (setup 1) + sizeIR (setup 2) + sizeIR finish ≤ 622408)
    (hc : ∀ t, cost (setup 0) t + cost (setup 1) t + cost (setup 2) t +
      cost finish t ≤ 250000000000000 + 309*t)
    (book : Digest → Log → Ledger) (law : ∀ vk, Accounted (book vk))
    (recover : ∀ vk, Recovers (indexed (ingest setup) finish) (book vk) vk) :
    CertificateR XB.declared6B (candidate (indexed (ingest setup) finish)) :=
  certificate_of_probe setup finish hs ho hf hout hz hc (fun vk L => (book vk L).value)
    (fun vk => (law vk).law) (fun vk => (recover vk).extract)

end
end Packed674.Machine
