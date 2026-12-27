import PrivateSeed

namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
open Machine BEEP.Grid Packed674.Columns14.Trial
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
attribute [local irreducible] Compact.eval Unified.Terminal.liveOk checkedData expand trialOpening14
  capture schedule P17B driveN trialSeed Trial.decode spliceShared cachedProject project flagB Extra.claim Extra.combined project14

noncomputable def frontClaim (r : Compact.Result × Extra) (front : Proof) :=
  r.2.combined (r.1.claim (headerView front))

theorem after_with (active : Bool) (cap : VF (Packed674.Compact.Result × Extra))
    (targetOf : Packed674.Compact.Result → Extra → FE2)
    (check : Packed674.Compact.Result → Extra → Equation → Bool)
    {token : ByteArray} {L : Log} {front : ByteArray}
    {u : Packed674.Wire.Cursor} {initial : Digest × Array Sample}
    (h : (afterWith active cap targetOf check token front u initial).runLog L = some true) :
    ∃ last : NS, ∃ r : Compact.Result × Extra, ∃ eq t,
      (Packed674.Wire.Anchored L u.st → Packed674.Wire.Anchored L last.st) ∧
      (∀ k : NS → OProg Bool, (k last).runLog L = some true →
        (driveN front [] schedule (privateStart u) k).runLog L = some true) ∧
      last.off = front.size ∧ last.buf.isEmpty = true ∧
      active = true ∧
      cap front last.acc.reverse = some (r,[]) ∧
      Packed674.Wire.Success L (trialOpening14 token packedSize (targetOf r.1 r.2) initial)
        {u with st := last.st,pending := last.buf} eq t ∧
      check r.1 r.2 eq = true := by
  unfold afterWith at h
  obtain ⟨last,hk,ha,hr⟩ := Front.walk_tracks front schedule simple_schedule (privateStart u) _ h
  dsimp only at hk
  split at hk
  · cases hk
  next ok =>
    simp at ok
    split at hk
    next r e claim =>
      have live := Front.live_guard claim
      rw [live] at claim
      obtain ⟨⟨result,t⟩,success,accept⟩ := Packed674.Wire.bind_inv hk
      cases result with
      | none => cases accept
      | some eq =>
        exact ⟨last,(r,e),eq,t,ha,hr,ok.1,ok.2,live,claim,success,Option.some.inj accept⟩
    next => cases hk

theorem after_raw {stmt : Digest} {token : ByteArray} {L : Log} {front : ByteArray}
    {u : Packed674.Wire.Cursor} {initial : Digest × Array Sample}
    (h : (afterSeed stmt token front u initial).runLog L = some true) :
    ∃ last : NS, ∃ r : Compact.Result × Extra, ∃ eq t,
      (Packed674.Wire.Anchored L u.st → Packed674.Wire.Anchored L last.st) ∧
      (∀ k : NS → OProg Bool, (k last).runLog L = some true →
        (driveN front [] schedule (privateStart u) k).runLog L = some true) ∧
      last.off = front.size ∧ last.buf.isEmpty = true ∧
      (Unified.Terminal.liveOk && checkedData.1 && flagB) = true ∧
      capture stmt front last.acc.reverse = some (r,[]) ∧
      Packed674.Wire.Success L (trialOpening14 token packedSize ((r.1.outputs (headerView front)).1 + r.2.target) initial)
        {u with st := last.st,pending := last.buf} eq t ∧
      (r.1.sp.1.point.length == 15 && r.1.sp.2.point.length == 15 &&
       eq.alphas.size == 12 && decide (97 ≤ eq.poly.size) &&
       cachedProject r.1 eq + project r.2 eq == eq.required) = true := by
  unfold afterSeed at h
  exact after_with _ _ _ _ h

theorem after_seed {stmt : Digest} {token : ByteArray} {L : Log} {front : ByteArray}
    {u : Packed674.Wire.Cursor} {initial : Digest × Array Sample}
    (h : (afterSeed stmt token front u initial).runLog L = some true) :
    ∃ last : NS, ∃ r : Compact.Result × Extra, ∃ eq t,
      (Packed674.Wire.Anchored L u.st → Packed674.Wire.Anchored L last.st) ∧
      (∀ k : NS → OProg Bool, (k last).runLog L = some true →
        (driveN front [] schedule (privateStart u) k).runLog L = some true) ∧
      last.off = front.size ∧ last.buf.isEmpty = true ∧
      (Unified.Terminal.liveOk && checkedData.1 && flagB) = true ∧
      capture stmt front last.acc.reverse = some (r,[]) ∧
      Packed674.Wire.Success L (trialOpening14 token packedSize (frontClaim r front).v initial)
        {u with st := last.st,pending := last.buf} eq t ∧
      eq.alphas.toList.length = 12 ∧ 97 ≤ eq.poly.size ∧
      project14 (frontClaim r front) eq = eq.required := by
  obtain ⟨last,r,eq,t,ha,hr,off,buf,live,claim,success,ok⟩ := after_raw h
  rw [Extra.target_eq] at success
  exact ⟨last,r,eq,t,ha,hr,off,buf,live,claim,success,
    Extra.check (x := headerView front) (r := r.1) (e := r.2) ok⟩

end Packed674.Columns14.Internal
