import PackedExtCascadeRead
namespace Packed674.Machine.Cascade
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

variable {c : Digest} {π : Proof} {L : Log}


set_option autoImplicit false
set_option maxHeartbeats 550000

def decodeLayer (k : Fin 3) := XIR.seq (load probe restore k) (Decoder.columns k)

def Task (k : Fin 3) (r : Reader c π L) (d : BEEP.Inputs) (v : Wire.State)
    (b : BEEP.Block) (W : BEEP.Weight) (P : E2[X]) (req : BEEP.Request) : Prop :=
  BEEP.Settled L k v b W P req →
  ∀ s : St, X.Inv s.M → Staged k r v.1.1 s.M → Points k L s.M →
    Tables k b.challenges P s.M →
    let t := semXIR (crTape c π L) (decodeLayer k) s
    BEEP.Obtained d k v b W t ∧ Retains s.M t.M

theorem task_of_assignments (k : Fin 3) (r : Reader c π L) (d : BEEP.Inputs) (v : Wire.State)
    (b : BEEP.Block) (W : BEEP.Weight) (P : E2[X]) (req : BEEP.Request)
    (raw : d.data k = rawRow k r v.1.1)
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (d.x k j).toNat)
    (hr : ¬ Repeats 16 (d.x k))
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
        Future.test (tree k) ((sites k (L.take r.cutoff) v.1.1 (d.x k) b.challenges P).image Fin.val ∪ extra))
      ∧ (∀ j : Position k, j.val ∈ ps → j.val ∉ extra → ∀ row,
      (tree k).Opened v.1.1 L j.val row →
      (tree k).Opened v.1.1 (L.take r.cutoff) j.val row ∧ (tree k).Clear r v.1.1 j.val))
    (hidden : ((sites k (L.take r.cutoff) v.1.1 (d.x k) b.challenges P).filter fun j =>
      ((tree k).point j.val).runLog L = none).card ≤ Future.slack (tree k))
    (each : ∀ R ∈ Charts.choices (d.x k), ∃ i : Fin m,
      BEEP.JointAssigned (d.x k) (rawRow k r v.1.1) L (plan i)
        (initialLayer k (d.x k) (rawRow k r v.1.1) W v.2.1.toE2 b.first.data.cs R) b) :

    Task k r d v b W P req := by
  intro settled s inv st points tables
  obtain ⟨hi,fr,deg,cand,decoded⟩ :=
    recover_settled k r v b W P req settled s inv (d.x k) st points consistent hr tables
      extra small plan ix live draws hidden each
  refine ⟨?_,fr⟩
  unfold BEEP.Obtained BEEP.Inputs.message
  rw [raw]
  exact ⟨hi,deg,cand,decoded⟩

end
end Packed674.Machine.Cascade
