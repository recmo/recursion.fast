import UnifiedEntry
import UnifiedSimulation

namespace Packed674.FiatShamir
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm6 Lvm6.X Lvm6.Inner4Ary
open RecursionFast.WitnessSending Lvm6.UnifiedPot
open Packed674.Unified
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- On every actual log below the collision and potential thresholds the
    combined extractor returns the requested witness, for any public key. -/
theorem extract_log (S : Submission) (hv : S.V = Vwith dispatch) (qv : S.qV = qVlvm)
    (terminal : XIR) (legacy : Digest → Proof → Log → Option Wit)
    (vk c : Digest) (π : Proof) (L : Log)
    (hs : isS π = true) (tagged : tag π = true)
    (clean : ¬ FullBad L) (small : jointPotential L < 1)
    (ok : (S.V vk c π).runLog L = some true) :
    ∃ w, Unified.Machine.E terminal (Unified.Machine.outside legacy) c π L = some w ∧
      Rel (S.acc vk) c w := by
  rw [hv,V_S dispatch vk c π hs,dispatch,ite_eq_left tagged] at ok
  exact Unified.Machine.entry_sound S hv qv terminal legacy vk c π L hs tagged
    (BipBridge.notStateHit_of_notFullBad clean)
    (recovery_at (not_fullBad4_of_not_fullBad clean) small vk π) ok

end Packed674.FiatShamir
