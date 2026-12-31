import Start76
import Grid76

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.CompactB
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive Machine Machine.Future
open PackedTable Table Chain Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open Packed674.Shared.PrivateGrid Packed674.Columns14.Internal
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
open Trial.Entry Trial.Entry.Capture LeanVM.Protocol.Verifier LeanVM.Protocol.Whir

variable {t : Public.Checked} {a b : Array Nat} {raw : ByteArray} {c : Digest}
    {r : Capture.Result} {q : Idx → E2} {x : Hdr}

theorem sharedReplay76 {ns : List NV}
    (cap : Capture.shared (DynamicMatrix.evaluate t.val a b) raw ns = some (r,[])) :
    ∃ e, Capture.captured raw r e ∧
      replayP (Capture.front (DynamicMatrix.entries76 t.val a b)) (ns.map (NV.val raw)) = some (e,[]) := by
  have rel := Capture.dynamic_twin t.val a b raw ns
  rw [cap] at rel
  generalize replayP (Capture.front (DynamicMatrix.entries76 t.val a b))
    (ns.map (NV.val raw)) = out at rel ⊢
  cases out with
  | none => cases rel
  | some z =>
    cases rel with
    | some h => exact ⟨z.1,h.1,congrArg some (Prod.ext rfl h.2)⟩

theorem sharedFinish76 {L hist : Log} {f : Dispatch} {head : ByteArray} (clean : ¬FullBad L)
    (live : (book (Machine.schedule (Trial.Entry.Opening.Trace.Route.dispatch f)) L).failed = false)
    (S : Spec (Capture.front (DynamicMatrix.entries76 t.val a b))
      (fun _ => ¬ Capture.recovered q head c x (DynamicMatrix.entries76 t.val a b))
      (fun e _ => ¬ Capture.post q head c e) Params17BS.εIB_enn 0 0)
    {s : Initial.Data} {z : NS}
    (tr : Trace L raw (Transcript.start s) z (Columns14.Internal.schedule.flatMap atoms))
    (pending : s.pending.size % 8 = 0) (prior : Prior76 L s.state hist)
    (fixed : Fixed76 f (sampleTest S) L hist privateGroups [] (Transcript.start s))
    (cap : Capture.shared (DynamicMatrix.evaluate t.val a b) raw z.acc.reverse = some (r,[]))
    (shape : Capture.shape r)
    (ok : LinkFold.holds q head c r (LinkFold.result r)) :
    Capture.recovered q head c x (DynamicMatrix.entries76 t.val a b) := by
  obtain ⟨e,eq,rep⟩ := sharedReplay76 (t := t) cap
  by_contra bad
  rw [privateGrouped] at tr

  have simple : ∀ a ∈ z.acc.reverse, simpleNV a :=
    fun a ha => tr.simple (by simp [Transcript.start]) a (List.mem_reverse.mp ha)
  obtain ⟨hr,he⟩ := reach_simple (Capture.front (DynamicMatrix.entries76 t.val a b)) raw e _ simple [] _ .nil
    (by rw [VerifierProgram.after]) rep
  rw [List.nil_append] at hr he
  have endV : S.V initial (evs raw z) = 1 :=
    le_antisymm (S.le_one _ _) (S.retEnd hr he (fun hd =>
      S.post hr he hd (Capture.post_of_captured q head c eq shape ok)))
  have startV : S.V initial [] = 0 := le_bot_iff.mp (S.start_V initial bad)
  have miss := flow76 S clean live tr privateOk privateAligned pending fixed prior .nil
    (show S.V initial [] ≠ 1 by rw [startV]; exact zero_ne_one)
    (show (Capture.front (DynamicMatrix.entries76 t.val a b)).after (evs raw z) ≠ none from he ▸ by simp)
  exact miss endV

end
end Packed674.BEEP.Grid
