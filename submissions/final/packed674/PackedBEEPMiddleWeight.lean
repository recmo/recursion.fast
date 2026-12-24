import PackedBEEPMixInput

namespace Packed674.Machine.Packet
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
open PackedTable Table Chain
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
noncomputable section

variable {L t : Log} {a : Packet} {π : Proof} {n : Nat} {s : Digest} {q : ByteArray} {u : Assignment keys}

attribute [local irreducible] mixInput exactInput
theorem Valid.middle_input (h : a.Valid L π) (tr : Trail L (a.tape π) t n s)
    (hi : 266 ≤ n) (hist : History L q t) (points : PointsOK u L 0) :
    mixInput u 0 1 firstWeightAt t (groupSeg a.exec.first.groupStart a.exec.i).query =
      exactInput a.exec.first a.weight := by
  refine tr.mix_input hist h.clean h.ver h.view (k := 0) (l := 1) (u := u) (o := 6416) (by decide) (by decide)
    schedule_fit.first h.hist.first h.hist.cs₀ h.run.first h.run.middleSeed (by decide) points
    (le_trans (by decide) hi) (le_trans (by decide) hi) h.hist.left.group
    (le_trans (by decide) hi) h.hist.left.beforeDraw ?_ ?_
  · exact tr.first_samples h.clean h.view (by omega) h.seeded h.before h.pending
  · exact h.weight_at tr (by omega) hist

theorem Valid.middle_at (h : a.Valid L π) (tr : Trail L (a.tape π) t n s)
    (hi : 267 ≤ n) (hist : History L q t) (points : PointsOK u L 0) :
    middleWeightAt u t = (a.exec.middleWeight a.weight,a.exec.a.2.1.toE2) := by
  obtain ⟨qr,field⟩ := tr.mix_data (l := 1) hist h.clean h.run.first hi h.hist.middle.state
  rw [middleWeightAt,nextWeightAt,qr,field,h.middle_input tr (by omega) hist points]
  exact exactInput_step h.run.first 1 _

theorem Valid.last_input (h : a.Valid L π) (tr : Trail L (a.tape π) t n s)
    (hi : 318 ≤ n) (hist : History L q t) (first : PointsOK u L 0) (middle : PointsOK u L 1) :
    mixInput u 1 2 (middleWeightAt u) t (groupSeg a.exec.middle.groupStart a.exec.j).query =
      exactInput a.exec.middle (a.exec.middleWeight a.weight) := by
  refine tr.mix_input hist h.clean h.ver h.view (k := 1) (l := 2) (u := u) (o := 12056) (by decide) (by decide)
    schedule_fit.middle h.hist.middle h.hist.cs₁ h.run.middle h.run.lastSeed (by decide) middle
    (le_trans (by decide) hi) (le_trans (by decide) hi) h.hist.right.group
    (le_trans (by decide) hi) h.hist.right.beforeDraw ?_ ?_
  · exact tr.after_seed (p := seedIndex 1) h.clean (lt_of_lt_of_le (by decide) hi)
      h.run.middleSeed h.run.first.auth h.hist.left.beforeDraw h.hist.left.draw
  · exact h.middle_at tr (by omega) hist first

theorem Valid.last_at (h : a.Valid L π) (tr : Trail L (a.tape π) t n s)
    (hi : 319 ≤ n) (hist : History L q t) (first : PointsOK u L 0) (middle : PointsOK u L 1) :
    lastWeightAt u t = (a.exec.finalWeight a.weight,a.exec.b.2.1.toE2) := by
  obtain ⟨qr,field⟩ := tr.mix_data (l := 2) hist h.clean h.run.middle hi h.hist.last.state
  rw [lastWeightAt,nextWeightAt,qr,field,h.last_input tr (by omega) hist first middle]
  exact exactInput_step h.run.middle 2 _

end
end Packed674.Machine.Packet
