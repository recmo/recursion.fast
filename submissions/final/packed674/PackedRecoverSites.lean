import PackedSites
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

variable {c : Digest} {π : Proof} {L : Log}

-- The tested set is fixed by the commitment prefix, completed table and folded target.
theorem recover_sites (k : Fin 3) (r : Reader c π L) (root : Digest)
    (s : St) (hs : X.Inv s.M) (x : Position k → Word) (stage : Staged k r root s.M)
    (points : ∀ j : Position k, DomainLog.point s.M k.val j.val = ((tree k).point j.val).runLog L)
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (hr : ¬ Repeats 16 x) (cs : Array (FE2 × FE2)) (P : E2[X]) (tb : Tables k cs P s.M)
    (extra : Finset Nat)
    (small : extra.card ≤ Future.slack (tree k))
    {plan : Future.Plan} {vk : Digest} (live : LiveTranscript (Future.book plan) L vk c π)
    {poly : Array FE2} {state last : Digest} {nonce : ByteArray} {ps : List Nat}
    {u : Wire.Cursor} {out : Array Sample}
    (hd : ((tree k).draw state nonce).runLog L = some (some (ps,last)))
    (evidence : Wire.Evidence (tree k) root L cs poly ps u #[] out)
    (assigned : ∀ pre a tail, L = (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail →
      pre ≠ [] ∧ plan.issue pre (digestBytes state ++ nonce) =
        Future.test (tree k) ((sites k (L.take r.cutoff) root x cs P).image Fin.val ∪ extra))
    (sampled : ∀ j : Position k, j.val ∈ ps → ∃ row,
      (tree k).Opened root L j.val row ∧ RowFold.result (x j) cs row = P.eval (embed (x j)))
    (early : ∀ j : Position k, j.val ∈ ps → j.val ∉ extra → ∀ row,
      (tree k).Opened root L j.val row →
      (tree k).Opened root (L.take r.cutoff) j.val row ∧ (tree k).Clear r root j.val)
    (hidden : ((sites k (L.take r.cutoff) root x cs P).filter fun j =>
      ((tree k).point j.val).runLog L = none).card ≤ Future.slack (tree k))
    (B : Tup E2 4 → Prop) (A : Nat → Nat)
    (good : ∀ R ∈ Charts.choices x,
      agreement k + 6 ≤ (agree (Charts.domain x) (fun _ => P)
        (foldsQ (Charts.domain x) (m := 0) 4 (cs.toList.map roundOf)
          (lanesWord (Charts.rows x (rawRow k r root) R)))).card →
      ¬ pulls (Charts.domain x) (m := 0) A (Recovery.degree k) 0 4 (cs.toList.map roundOf)
      (lanesWord (Charts.rows x (rawRow k r root) R)) B (fun _ => P)) :
    let t := semXIR (crTape c π L) (.seq (load probe restore k) (Decoder.columns k)) s
    X.Inv t.M ∧ Retains s.M t.M ∧ ∃ T : Tup E2 4, DegLE (Recovery.degree k) T ∧ ¬ B T ∧
      ∀ a < 32, ∀ j ≤ Recovery.degree k, rdK t.M (Decoder.destination k a+j) =
        Samples.project k a ((lanesPoly T (Recovery.slot a)).coeff j) := by
  refine recover_drawn k r root s hs x stage (fun j z h => consistent j z ((points j).symm.trans h))
    hr cs P tb (sites k (L.take r.cutoff) root x cs P) extra small live hd evidence assigned ?_
    (fun j hj => (sites_hit (r := r) hj).2) ?_ B A good
  · intro j hj row op
    by_cases ex : j ∈ extra
    · exact mem_union_right _ ex
    let i : Position k := ⟨j,lt_of_lt_of_eq op.1 (by fin_cases k <;> decide)⟩
    obtain ⟨data,opened,eq⟩ := sampled i hj
    obtain ⟨before,clear⟩ := early i hj ex data opened
    exact mem_union_left _ (mem_image.mpr ⟨i,sites_opened s hs stage i before clear eq,rfl⟩)
  · rw [sites_hidden]
    simpa only [points] using hidden

end
end Packed674.Machine
