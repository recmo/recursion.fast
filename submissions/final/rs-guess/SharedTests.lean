import SharedGridTwin
import PackedBundle0362

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.CompactB
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive Machine Machine.Future
open PackedTable Table Chain Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
noncomputable section

def sharedProgram (x : Hdr) :=
  Shared.gridFront Packed674.Compact.columns Unified.Terminal.liveLay x

def sharedSpec (x : Hdr) (s : Stack) (low : IsLowB s)
    (hs : Packed674.Unified.Terminal.liveOk = true) :=
  Shared.gridSpec Packed674.Compact.columns Packed674.Compact.columns_fit x s low
    Unified.Terminal.liveLay (Unified.Terminal.live_sound hs).1

def sharedChoose (x : Hdr) (s : Stack) : List Ev → Nat → Test :=
  if hs : Packed674.Unified.Terminal.liveOk = true then
    if low : IsLowB s then sampleTest (sharedSpec x s low hs) else fun _ _ => .skip
  else fun _ _ => .skip

def sharedGroups : List Group := (Columns14.SharedLayout.schedule.flatMap atoms).foldr addAtom []

theorem sharedGrouped : Columns14.SharedLayout.schedule.flatMap atoms = sharedGroups.flatMap code := by decide +kernel
theorem sharedDraws : (sharedGroups.map width).sum = 117 := by decide +kernel
theorem sharedOk : sharedGroups.all (fun g => !g.1.isEmpty && g.1.all (· != 0)) := by decide +kernel
theorem sharedAligned : sharedGroups.all (fun g => decide (g.1.sum % 8 = 0)) := by decide +kernel

variable {L t : Log}
theorem sharedFinish {f : Dispatch} (clean : ¬FullBad L)
    (live : (book (Machine.schedule (demands f)) L).failed = false)
    {x : Hdr} {s : Stack} (low : IsLowB s)
    (st : Packed674.Unified.Terminal.liveOk = true)
    {b : Wire.Cursor} {z : NS} {raw : ByteArray}
    (tr : Trace L raw (Front.startState b) z (sharedGroups.flatMap code))
    (pending : b.pending.size = 96) (prior : Prior L b.st t)
    (fixed : Fixed f (sampleTest (sharedSpec x s low st)) L t sharedGroups [] (Front.startState b))
    {out : StackClaim6} (rep : replayP (sharedProgram x) (z.acc.reverse.map (NV.val raw)) = some (out,[]))
    (holds : out.Holds 21 s) : Packed674.Unified.Terminal.Grid.Compact.good Packed674.Compact.columns Packed674.Unified.Terminal.liveLay x s := by
  by_contra bad
  let S := sharedSpec x s low st
  have simple : ∀ a ∈ z.acc.reverse, simpleNV a :=
    fun a ha => tr.simple (by simp [Front.startState]) a (List.mem_reverse.mp ha)
  obtain ⟨hr,he⟩ := reach_simple (sharedProgram x) raw out _ simple [] _ .nil
    (by rw [VerifierProgram.after]) rep
  rw [List.nil_append] at hr he
  have endV : S.V initial (evs raw z) = 1 :=
    le_antisymm (S.le_one _ _) (S.retEnd hr he (fun hd => S.post hr he hd holds))
  have startV : S.V initial [] = 0 := le_bot_iff.mp (S.start_V initial bad)
  have miss := flow S clean live tr sharedOk sharedAligned (by change b.pending.size % 8 = 0; rw [pending]) fixed prior .nil
    (show S.V initial [] ≠ 1 by rw [startV]; exact zero_ne_one)
    (show (sharedProgram x).after (evs raw z) ≠ none from he ▸ by simp)
  exact miss endV

end
end Packed674.BEEP.Grid
#print axioms Packed674.BEEP.Grid.sharedFinish
