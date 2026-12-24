import PackedBEEPGridStart

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.CompactB
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive Machine Machine.Future
open PackedTable Table Chain Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 10000
noncomputable section

variable {L t more pre tail : Log} {q : ByteArray} {π : Proof} {a : Packet} {u : Assignment keys}

theorem valid_trace (h : a.Valid L π) :
    Trace L a.front (Front.startState a.u) a.last (groups.flatMap code) := by
  let k := fun z : NS => OProg.ret (decide (z = a.last))
  obtain ⟨z,ok,tr⟩ := walk_runs Front.schedule Front.simple_schedule (Front.startState a.u) k
    (h.drive k (by simp [k,OProg.runLog]))
  simp [k,OProg.runLog] at ok
  subst z
  rwa [grouped] at tr

theorem finish {f : Dispatch} (clean : ¬FullBad L)
    (live : (book (Machine.schedule (demands f)) L).failed = false)
    {x : Hdr} {s : Stack} (low : IsLowB s)
    (st : PhB.StaticB (iBdep x).Ti0 (iBdep x).Ti1 (iBdep x).acc)
    {b : Wire.Cursor} {z : NS} {raw : ByteArray}
    (tr : Trace L raw (Front.startState b) z (groups.flatMap code))
    (pending : b.pending.size = 96) (prior : Prior L b.st t)
    (fixed : Fixed f (sampleTest (gridSpec x s low st)) L t groups [] (Front.startState b))
    {out : StackClaim6} (rep : replayP (frontProgram x) (z.acc.reverse.map (NV.val raw)) = some (out,[]))
    (holds : out.Holds 21 s) : GoodPB (iBdep x) s := by
  by_contra bad
  let S := gridSpec x s low st
  have simple : ∀ a ∈ z.acc.reverse, simpleNV a :=
    fun a ha => tr.simple (by simp [Front.startState]) a (List.mem_reverse.mp ha)
  obtain ⟨hr,he⟩ := reach_simple (frontProgram x) raw out _ simple [] _ .nil
    (by rw [VerifierProgram.after]) rep
  rw [List.nil_append] at hr he
  have endV : S.V initial (evs raw z) = 1 :=
    le_antisymm (S.le_one _ _) (S.retEnd hr he (fun hd => S.post hr he hd holds))
  have startV : S.V initial [] = 0 := le_bot_iff.mp (S.start_V initial ⟨initial_word,bad⟩)
  have miss := flow S clean live tr ok aligned (by change b.pending.size % 8 = 0; rw [pending]) fixed prior .nil
    (show S.V initial [] ≠ 1 by rw [startV]; exact zero_ne_one)
    (show (frontProgram x).after (evs raw z) ≠ none from he ▸ by simp)
  exact miss endV

end
end Packed674.BEEP.Grid
