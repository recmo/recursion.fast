import PackedNodeReplay
import PackedHistoryPacket
import CombinedCommit

namespace Packed674.Machine.Packet
open RecursionFast Lvm Lvm.FS Lvm.Replay Lvm6 Lvm6.V Lvm6.Subfield32.Fast
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {a : Packet} {π : Proof} {L : Log}

theorem Valid.front_replay (h : a.Valid L π) (flag : V.flagB = true) :
    replayP (BEEP.frontProgram (hdrView P17B (hdrBytesB a.front)))
      (a.last.acc.reverse.map (NV.val a.front)) = some (a.cl.dec,[]) :=
  BEEP.frontWitness_replay flag h.frontClaim

theorem cube_holds {q : Stack} {cl : StackClaim6}
    (h : Ring.Claim.Holds 21 cl (fun v => q (bitsToNat v))) :
    StackClaim6.Holds 21 cl q := by
  unfold Ring.Claim.Holds at h
  unfold StackClaim6.Holds
  rw [← h, ← (bitsEquiv 21).sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [bitsEquiv_val, Subfield32.Deployed.boolPt_bitsB]
  rfl

theorem Valid.phase (h : a.Valid L π) (flag : V.flagB = true) {q : Stack}
    (holds : Ring.Claim.Holds 21 a.cl.dec (fun v => q (bitsToNat v))) :
    ∃ out, replayP (BEEP.frontProgram (hdrView P17B (hdrBytesB a.front)))
        (a.last.acc.reverse.map (NV.val a.front)) = some (out,[]) ∧
      StackClaim6.Holds 21 out q :=
  ⟨a.cl.dec, h.front_replay flag, cube_holds holds⟩

end Packed674.Machine.Packet
