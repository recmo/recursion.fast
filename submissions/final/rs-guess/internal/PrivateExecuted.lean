import PrivateRoute
import PrivateRun

-- Adapted from SharedReplay for the statement-seeded opening.
namespace Packed674.Columns14.PrivateEntry
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Lvm6.Subfield32.Fast LeanVM.Parameters Lvm6.UnifiedPot
open Machine Unified.Terminal Unified.Emit Lvm.Bip Lvm.FS Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir

-- A scanner run on any valid initial state installs all twelve
-- challenge pairs from the same execution used in the public check.
open RowFold in
def LoadedChallenges (c : Digest) (pi : Proof) (L : Log) (e : BEEP.Execution) : Prop :=
  ∀ s : St, pi.size ≤ 8*outCap → (∀ x ∈ L, x.1.size < 2 ^ 64) →
    (extractorInput c pi L).length ≤ 2 ^ 64 → X.Inv s.M → XB.mem6B ≤ s.M.size →
    rd s.M pLSlot = toWord (posL pi.size) →
    let t := semXIR (crTape c pi L) SharedChain.stage s
    X.Inv t.M ∧ (∀ k, Challenges k (Input.blocks e k) t.M) ∧
    ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) → (z < denseBase ∨ denseBase + 2236 ≤ z) →
      Machine.Chain.Outside z → rd t.M z = rd s.M z

theorem load_challenges {c : Digest} {pi : Proof} {L : Log} {e : BEEP.Execution}
    (room : 19638 ≤ pi.size) (clean : ¬FullBad L)
    (history : ∀ k, SharedChain.Captured L (replayPrefix c pi) (SharedChain.startAt k) (Input.blocks e k)) :
    LoadedChallenges c pi L e := by
  intro s hp hq ht hs hz slot
  exact SharedChain.stage_sem c pi L s hp hq ht hs hz slot room clean (Input.blocks e) history

open Lvm6.V in
/-- A single execution accounts for the public check and all six input slices. -/
def Executed (L : Log) (vk c : Digest) (pi : Proof) : Prop :=
  19638 ≤ pi.size ∧
  ∃ logical front a st u initial, ∃ last : NS, ∃ r : Compact.Result × Internal.Extra, ∃ eq e,
    Internal.unpack vk c pi = some logical ∧ Internal.expand logical = some front ∧
    front.size = Internal.logicalSize ∧
    Internal.matchesHeader vk c front = true ∧
    (q0Q,a) ∈ L ∧ (digestBytes a ++ (front.extract 0 120).extract 0 56,st) ∈ L ∧
    Packed674.Wire.Anchored L st ∧
    Packed674.Wire.Success L (Trial.trialSeed .first)
      {pi := logical,st,k := Internal.packedSize,path := Internal.packedSize+13768} initial u ∧
    SharedChain.View logical front (logicalPrefix logical front) ∧
    SharedChain.target (replayPrefix c pi) = SharedChain.target (logicalPrefix logical front) ∧
    let x := Internal.frontClaim r front
    Packed674.Wire.Anchored L last.st ∧
    (∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Internal.schedule (BEEP.Grid.privateStart u) k).runLog L = some true) ∧
    last.off = front.size ∧ last.buf.isEmpty = true ∧ liveOk = true ∧
    Internal.capture c front last.acc.reverse = some (r,[]) ∧
    Trial.Run (pi.extract PolyLog.tokenAt (PolyLog.tokenAt+32)) L {pi := logical,st,k := Internal.packedSize,path := Internal.packedSize+13768}
      u {u with st := last.st,pending := last.buf} x.v initial eq e ∧
    SharedChain.At L (logicalPrefix logical front) 152 last.st ∧
    SharedChain.HistoryAt L (logicalPrefix logical front) logical e ∧
    (∀ k, SharedChain.Captured L (replayPrefix c pi) (SharedChain.startAt k) (Input.blocks e k)) ∧
    LoadedChallenges c pi L e ∧
    eq.alphas.toList.length = 12 ∧ 97 ≤ eq.poly.size ∧
    project14 x eq = eq.required


attribute [local irreducible] Compact.eval liveOk Internal.expand Internal.unpack Trial.trialOpening14 Internal.capture Internal.schedule P17B Lvm6.V.driveN Trial.trialSeed Internal.OpeningTrace project14 Internal.frontClaim Internal.verify
theorem executed {L : Log} {vk c : Digest} {pi : Proof}
    (valid : layout vk c pi = true) (accepted : (Internal.verify vk c pi).runLog L = some true)
    (clean : ¬FullBad L) : Executed L vk c pi := by
  obtain ⟨_,logical,restore,run⟩ := Internal.unpacked accepted
  obtain ⟨room,front,a,st,u,initial,expand,size,hdr,q₀,q₁,anchor,seeded,rest⟩ := Internal.start_ok run
  obtain ⟨last,r,eq,t,anchored,walk,off,empty,live,capture,opened,check⟩ := Internal.after_seed rest
  obtain ⟨len,same,_⟩ := layout_spec valid restore expand
  have trace := Internal.opening_trace opened
  have al := anchored (BEEP.TrialProof.seed_run seeded anchor).1
  let i : Packed674.Wire.Cursor := {pi := logical,st,k := Internal.packedSize,path := Internal.packedSize+13768}
  let l := {u with st := last.st,pending := last.buf}
  have first : BEEP.TrialProof.Seeded L 0 initial i u := ⟨seeded,anchor⟩
  obtain ⟨e,run,_⟩ := Trial.execution (c := l) first al trace
  have room : 15592 ≤ logical.size := le_trans (by decide) room
  have view := SharedChain.virtual_view (π := logical) (front := front) (by omega) size
  have unique : (L.map Prod.fst).Nodup := Classical.byContradiction fun hn => clean (.inl hn)
  obtain ⟨mix,hv,atStart⟩ := SharedChain.starting view unique q₀ q₁ seeded walk empty al run
  have replay := SharedChain.history view run hv atStart
  have sameTarget := congrArg SharedChain.target same
  exact ⟨len,logical,front,a,st,u,initial,last,r,eq,e,restore,expand,size,hdr,q₀,q₁,
    anchor,seeded,view,sameTarget,
    al,walk,off,empty,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp live).1).1,
    capture,run,mix,replay,replay.captured sameTarget,
    load_challenges len clean (replay.captured sameTarget),check⟩

end Packed674.Columns14.PrivateEntry
