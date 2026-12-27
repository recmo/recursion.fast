import PrivateAcceptance

namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
open Machine BEEP.Grid Packed674.Columns14.Trial
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
attribute [local irreducible] Compact.eval Unified.Terminal.liveOk checkedData expand trialOpening14
  capture schedule P17B driveN trialSeed Trial.decode spliceShared cachedProject project flagB
  frontClaim verify unpack OpeningTrace

theorem accepted_opening {L : Log} {vk c : Digest} {pi : Proof}
    (h : (verify vk c pi).runLog L = some true) :
    PolyLog.tokenAt+32 ≤ pi.size ∧
    ∃ logical front a st u initial last r eq t,
      unpack vk c pi = some logical ∧ expand logical = some front ∧
      matchesHeader vk c front = true ∧
      (q0Q,a) ∈ L ∧ (digestBytes a ++ (front.extract 0 120).extract 0 56,st) ∈ L ∧
      Packed674.Wire.Anchored L st ∧
      Packed674.Wire.Success L (trialSeed .first)
        {pi := logical,st,k := packedSize,path := packedSize+13768} initial u ∧
      (∀ k : NS → OProg Bool, (k last).runLog L = some true →
        (driveN front [] schedule (privateStart u) k).runLog L = some true) ∧
      (Unified.Terminal.liveOk && checkedData.1 && flagB) = true ∧
      capture c front last.acc.reverse = some (r,[]) ∧
      OpeningTrace (pi.extract PolyLog.tokenAt (PolyLog.tokenAt+32)) L packedSize
        (frontClaim r front).v initial {u with st := last.st,pending := last.buf} eq t ∧
      eq.alphas.toList.length = 12 ∧ 97 ≤ eq.poly.size ∧
      project14 (frontClaim r front) eq = eq.required := by
  obtain ⟨fits,logical,decode,run⟩ := unpacked h
  obtain ⟨_,front,a,st,u,initial,expand,_,hdr,first,second,anchor,seed,rest⟩ := start_ok run
  obtain ⟨last,r,eq,t,_,drive,_,_,guard,cap,opened,check⟩ := after_seed rest
  exact ⟨fits,logical,front,a,st,u,initial,last,r,eq,t,decode,expand,hdr,first,second,
    anchor,seed,drive,guard,cap,opening_trace opened,check⟩

end Packed674.Columns14.Internal
