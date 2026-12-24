import PackedChartAgreement
import PackedCoverage
import PackedDrawQuota

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

variable {c : Digest} {π : Proof} {L : Log}

-- The finite family covers every possible selection of duplicate coordinates.
theorem recover_drawn (k : Fin 3) (r : Reader c π L) (root : Digest)
    (s : St) (hs : X.Inv s.M) (x : Position k → Word) (stage : Staged k r root s.M)
    (points : ∀ j : Position k, ∀ z, DomainLog.point s.M k.val j.val = some z → z = (x j).toNat)
    (hr : ¬ Repeats 16 x) (cs : Array (FE2 × FE2)) (P : E2[X]) (tb : Tables k cs P s.M)
    (S : Finset (Position k)) (extra : Finset Nat)
    (small : extra.card ≤ Future.slack (tree k))
    {plan : Future.Plan} {vk : Digest} (live : LiveTranscript (Future.book plan) L vk c π)
    {poly : Array FE2} {state last : Digest} {nonce : ByteArray} {ps : List Nat}
    {u : Wire.Cursor} {out : Array Sample}
    (hd : ((tree k).draw state nonce).runLog L = some (some (ps,last)))
    (evidence : Wire.Evidence (tree k) root L cs poly ps u #[] out)
    (assigned : ∀ pre a tail, L = (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail →
      pre ≠ [] ∧ plan.issue pre (digestBytes state ++ nonce) =
        Future.test (tree k) (S.image Fin.val ∪ extra))
    (cover : ∀ j ∈ ps, ∀ row, (tree k).Opened root L j row → j ∈ S.image Fin.val ∪ extra)
    (matched : ∀ j ∈ S, RowFold.result (x j) cs (rawRow k r root j) = P.eval (embed (x j)))
    (hidden : (S \ S.filter (fun j => present k r root s.M j = true)).card ≤ Future.slack (tree k))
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
  have opened : ∀ j ∈ ps, ∃ row, (tree k).Opened root L j row := by
    clear hd cover
    generalize (#[] : Array Sample) = rows₀ at evidence
    induction evidence with
    | done => simp
    | @step p ps _ _ _ _ row _ _ _ op _ ih =>
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hm
      · exact ⟨row,op⟩
      · exact ih _ hm
  have pos : ∀ j ∈ ps, j ∈ S.image Fin.val ∪ extra := by
    intro j hj
    obtain ⟨row,hrow⟩ := opened _ hj
    exact cover _ hj row hrow
  have mem : nonce.size = 8 ∧ ∃ a, (digestBytes state ++ nonce,a) ∈ L := by
    unfold Layer.draw at hd
    split at hd
    next hn =>
      obtain ⟨a,ma,_⟩ := Layer.query_inv hd
      exact ⟨hn,a,ma⟩
    next => cases hd
  obtain ⟨_,a,ma⟩ := mem
  obtain ⟨pre,tail,eq⟩ := List.append_of_mem ma
  rw [show (digestBytes state ++ nonce,a)::tail = [(digestBytes state ++ nonce,a)] ++ tail from rfl,
    ← List.append_assoc] at eq
  obtain ⟨ne,issue⟩ := assigned pre a tail eq
  have clean := live.clean
  have alive := live.live
  rw [eq] at clean alive hd
  have miss : (S \ ((List.finRange _).filter
      (accepts (present k r root s.M) x (rawRow k r root) cs P)).toFinset).card ≤
      Future.slack (tree k) := by
    refine le_trans (card_le_card (sdiff_subset_sdiff (Subset.refl _) ?_)) hidden
    intro j hj
    obtain ⟨mem,vis⟩ := mem_filter.mp hj
    apply List.mem_toFinset.mpr
    exact List.mem_filter.mpr ⟨List.mem_finRange _,Bool.and_eq_true_iff.mpr
      ⟨vis,decide_eq_true (matched j mem)⟩⟩
  have quota := Future.draw_quota S extra small _ miss ne clean alive hd issue pos
  exact recover_layer k r root s hs x _ _ (coverage stage points) hr cs P tb S _ le_rfl quota.2 B A
    fun R hR => good R hR (Charts.folded_agreement x hr R S quota.1 _ cs tb.ch.1 P matched)

end
end Packed674.Machine
