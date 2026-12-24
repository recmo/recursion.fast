import PackedSchedule
import PackedBEEPForward
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

variable {c : Digest} {π : Proof} {L : Log}

-- The tested set is fixed by the commitment prefix, completed table and folded target.
theorem recover_beep (k : Fin 3) (r : Reader c π L) (root : Digest)
    (s : St) (hs : X.Inv s.M) (x : Position k → Word) (stage : Staged k r root s.M)
    (points : ∀ j : Position k, DomainLog.point s.M k.val j.val = ((tree k).point j.val).runLog L)
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (hr : ¬ Repeats 16 x) (cs : Array (FE2 × FE2)) (P : E2[X]) (tb : Tables k cs P s.M)
    (extra : Finset Nat)
    (small : extra.card ≤ Future.slack (tree k))
    {m : Nat} (plan : Fin m → Future.Plan) (ix : Fin m)
    {vk : Digest} (live : ∀ i, LiveTranscript (Future.book (plan i)) L vk c π)
    {poly : Array FE2} {state last : Digest} {nonce : ByteArray} {ps : List Nat}
    {u : Wire.Cursor} {out : Array Sample}
    (hd : ((tree k).draw state nonce).runLog L = some (some (ps,last)))
    (evidence : Wire.Evidence (tree k) root L cs poly ps u #[] out)
    (assigned : ∀ pre a tail, L = (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail →
      pre ≠ [] ∧ (plan ix).issue pre (digestBytes state ++ nonce) =
        Future.test (tree k) ((sites k (L.take r.cutoff) root x cs P).image Fin.val ∪ extra))
    (sampled : ∀ j : Position k, j.val ∈ ps → ∃ row,
      (tree k).Opened root L j.val row ∧ RowFold.result (x j) cs row = P.eval (embed (x j)))
    (early : ∀ j : Position k, j.val ∈ ps → j.val ∉ extra → ∀ row,
      (tree k).Opened root L j.val row →
      (tree k).Opened root (L.take r.cutoff) j.val row ∧ (tree k).Clear r root j.val)
    (hidden : ((sites k (L.take r.cutoff) root x cs P).filter fun j =>
      ((tree k).point j.val).runLog L = none).card ≤ Future.slack (tree k))
    (B : Tup E2 4 → Prop) (b : BEEP.Block) (observed : b.Observed L k)
    (challenges : b.challenges = cs) (holds : Adaptive.passes b.last.out (m := 0) (fun _ => P))
    (each : ∀ R ∈ Charts.choices x, ∃ (i : Fin m) (a : BEEP.LayerState x 4),
      a.word = lanesWord (Charts.rows x (rawRow k r root) R) ∧ a.reject = B ∧
      BEEP.Assigned x L (plan i) a b ∧
      BEEP.safe (Charts.domain x) (Recovery.degree k) (agreement k + 2) a b.first.data.cs ∧
      (BEEP.endpoint x a b).weight (fun _ => P) = (BEEP.endpoint x a b).claim) :
    let t := semXIR (crTape c π L) (.seq (load probe restore k) (Decoder.columns k)) s
    X.Inv t.M ∧ Retains s.M t.M ∧ ∃ T : Tup E2 4, DegLE (Recovery.degree k) T ∧ ¬ B T ∧
      ∀ a < 32, ∀ j ≤ Recovery.degree k, rdK t.M (Decoder.destination k a+j) =
        Samples.project k a ((lanesPoly T (Recovery.slot a)).coeff j) := by
  refine recover_sites k r root s hs x stage points consistent hr cs P tb extra small
    (live ix) hd evidence assigned sampled early hidden B (BEEP.floor k) ?_
  intro R hR enough
  obtain ⟨i,a,word,reject,scheduled,start,eq⟩ := each R hR
  have g := BEEP.good x a b observed (live i).clean (live i).live scheduled start
    (fun _ => P) (fun _ => Nat.le_of_lt_succ tb.tab.1) holds eq
  rw [challenges,word,reject] at g
  exact g enough

end
end Packed674.Machine
