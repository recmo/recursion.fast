import PackedBEEPSelection
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

variable {c : Digest} {π : Proof} {L : Log}

-- The tested set is fixed by the commitment prefix, completed table and folded target.
theorem recover_settled (k : Fin 3) (r : Reader c π L) (v : Wire.State)
    (b : BEEP.Block) (W : BEEP.Weight) (P : E2[X]) (req : BEEP.Request)
    (settled : BEEP.Settled L k v b W P req)
    (s : St) (hs : X.Inv s.M) (x : Position k → Word) (stage : Staged k r v.1.1 s.M)
    (points : ∀ j : Position k, DomainLog.point s.M k.val j.val = ((tree k).point j.val).runLog L)
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (hr : ¬ Repeats 16 x) (tb : Tables k b.challenges P s.M)
    (extra : Finset Nat)
    (small : extra.card ≤ Future.slack (tree k))
    {m : Nat} (plan : Fin m → Future.Plan) (ix : Fin m)
    {vk : Digest} (live : ∀ i, LiveTranscript (Future.book (plan i)) L vk c π)
    (draws : ∀ {poly : Array FE2} {last : Digest} {ps : List Nat}
    {u : Wire.Cursor} {out : Array Sample},
      Wire.Anchored L req.state →
      ((tree k).draw req.state req.nonce).runLog L = some (some (ps,last)) → ps.length = (tree k).draws →
      Wire.Evidence (tree k) v.1.1 L b.challenges poly ps u #[] out →
      (∀ pre a tail, L = (pre ++ [(req.query,a)]) ++ tail →
      pre ≠ [] ∧ (plan ix).issue pre req.query =
        Future.test (tree k) ((sites k (L.take r.cutoff) v.1.1 x b.challenges P).image Fin.val ∪ extra))
      ∧ (∀ j : Position k, j.val ∈ ps → j.val ∉ extra → ∀ row,
      (tree k).Opened v.1.1 L j.val row →
      (tree k).Opened v.1.1 (L.take r.cutoff) j.val row ∧ (tree k).Clear r v.1.1 j.val))
    (hidden : ((sites k (L.take r.cutoff) v.1.1 x b.challenges P).filter fun j =>
      ((tree k).point j.val).runLog L = none).card ≤ Future.slack (tree k))
    (each : ∀ R ∈ Charts.choices x, ∃ i : Fin m,
      BEEP.JointAssigned x (rawRow k r v.1.1) L (plan i)
        (initialLayer k x (rawRow k r v.1.1) W v.2.1.toE2 b.first.data.cs R) b) :
    let t := semXIR (crTape c π L) (.seq (load probe restore k) (Decoder.columns k)) s
    let T := BEEP.select x (rawRow k r v.1.1) b.first.data.cs
    X.Inv t.M ∧ Retains s.M t.M ∧ DegLE (Recovery.degree k) T ∧
      Candidate k x (rawRow k r v.1.1) W v.2.1.toE2 b.first.data.cs T ∧
      ∀ a < 32, ∀ j ≤ Recovery.degree k, rdK t.M (Decoder.destination k a+j) =
        Samples.project k a ((lanesPoly T (Recovery.slot a)).coeff j) := by
  obtain ⟨poly,ps,last,u,out,anchor,hd,len,ev,sampled⟩ := settled.draws
  obtain ⟨assigned,early⟩ := draws anchor hd len ev
  let B := fun T => ¬Candidate k x (rawRow k r v.1.1) W v.2.1.toE2 b.first.data.cs T
  have h := recover_beep k r v.1.1 s hs x stage points consistent hr b.challenges P tb extra small
    plan ix live hd ev assigned (sampled x consistent) early hidden B b settled.observed rfl settled.holds
    (by
      intro R hR
      obtain ⟨i,scheduled⟩ := each R hR
      exact ⟨i,initialLayer k x (rawRow k r v.1.1) W v.2.1.toE2 b.first.data.cs R,rfl,rfl,
        scheduled.assigned _ _,initial_safe _ _ _ _ _ _ _ hR,settled.endpoint x _ rfl rfl⟩)
  obtain ⟨inv,fr,T,deg,good,coeff⟩ := h
  have cand := not_not.mp good
  obtain ⟨i,scheduled⟩ := each ∅ (by simp [Charts.choices])
  have eq := BEEP.select_eq x (rawRow k r v.1.1) settled deg cand (live i).clean (live i).live
    (lanesWord (Charts.rows x (rawRow k r v.1.1) ∅)) scheduled.1
  subst T
  exact ⟨inv,fr,deg,cand,coeff⟩

end
end Packed674.Machine
