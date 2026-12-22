import PackedBEEPPureCascade
import PackedBEEPDrawSites

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters Recovery Chain
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

variable {L : Log} {k : Fin 3} {b : BEEP.Block} {pre : Log} {v : Wire.State}
    {P : E2[X]} {req : BEEP.Request} {W : BEEP.Weight}

theorem pure_layer (d : BEEP.Inputs) (data : d.data k = pureData k pre v.1.1) (clean : ¬FullBad L)
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (d.x k j).toNat)
    (hr : ¬ Repeats 16 (d.x k))
    (extra : Extras) (small : (extra k (drawPrefix L req) v.1.1).card ≤ Future.slack (tree k))
    {m : Nat} (plan : Fin m → Future.Plan) (ix : Fin m)
    (live : ∀ i, (Future.book (plan i) L).failed = false)
    (assigned : PositionsAssigned k L req (plan ix) pre v.1.1 (d.x k) b.challenges P extra)
    (early : ∀ {poly : Array FE2} {last : Digest} {ps : List Nat}
      {u : Wire.Cursor} {out : Array Sample},
      Wire.Anchored L req.state →
      ((tree k).draw req.state req.nonce).runLog L = some (some (ps,last)) → ps.length = (tree k).draws →
      Wire.Evidence (tree k) v.1.1 L b.challenges poly ps u #[] out →
      ∀ j : Position k, j.val ∈ ps → j.val ∉ extra k (drawPrefix L req) v.1.1 → ∀ row,
        (tree k).Opened v.1.1 L j.val row → (tree k).prefixRow pre v.1.1 j.val = some row)
    (each : ∀ R ∈ Charts.choices (d.x k), ∃ i : Fin m,
      BEEP.JointAssigned (d.x k) (pureData k pre v.1.1) L (plan i)
        (initialLayer k (d.x k) (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs R) b) :
    BEEP.PureRecover d L k v b W P req := by
  intro settled deg
  unfold BEEP.PureObtained BEEP.Inputs.message
  rw [data]
  exact pure_recover_settled settled deg clean consistent hr _ small plan ix live assigned early each

end
end Packed674.Machine
