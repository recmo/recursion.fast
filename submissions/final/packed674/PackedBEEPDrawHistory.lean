import PackedBEEPFoldHistory
import PackedBEEPDrawSites
import PackedHistoryPacket

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

variable {L t : Log} {v π front : Proof} {k : Fin 3} {req : Request}

theorem nonce_cap (req : Request) : req.query.size ≤ queryCap := by
  rw [Request.query,ByteArray.size_append,
    show (digestBytes req.state).size = 32 from req.state.size_toArray,Request.nonce,ByteArray.size_extract]
  unfold queryCap
  omega

theorem early_draw_history (ne : k ≠ 2) (a : At L v (drawIndex k) req.state)
    (ver : (piece v (span 1)).data.getD 7 0 = 3) : ∃ t, DrawHistory L v k req t := by
  obtain ⟨t,h,tr⟩ := a.trail_for (by fin_cases k <;> decide) ver req.nonce (nonce_cap req)
  refine ⟨t,h,tr.len,⟨req.state,?_⟩,?_⟩
  · rw [drawPast,drawSpan,ite_eq_right ne,ite_eq_right ne]; exact tr
  · intro pre prev
    rw [drawPast,ite_eq_right ne]
    exact ⟨_,prev⟩

def terminalAt (t : Log) : Array FE2 :=
  let q := (t.head?.getD default).1
  Array.ofFn fun i : Fin 132 => readE (q.extract 32 (32+2112)) (16*i.val)

theorem history_tail {q : ByteArray} {pair : ByteArray × Digest} (h : History L q (pair::t))
    (ne : t ≠ []) : ∃ z, History L z t := by
  cases h with
  | start => contradiction
  | next past _ _ => exact ⟨_,past⟩

theorem final_draw_history {st z : Wire.State} {b : Block} {c w : Wire.Cursor}
    (h : View π front v) (run : FinalRun L st z c w b req)
    (a : CursorAt L v π 319 16416 0 c)
    (ver : (piece v (span 1)).data.getD 7 0 = 3) :
    ∃ t, DrawHistory L v 2 req t ∧ terminalAt t = z.2.2.2.2.2 := by
  obtain ⟨ss,u,high,fold,read,poly⟩ := run.terminalLink
  obtain ⟨_,endFold⟩ := folds_trace h fold.run (by decide) (by decide) schedule_fit.last a
  obtain ⟨_,_,len,eq⟩ := Wire.take_ok read
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,empty,_⟩ := fold.layout
  have pen : req.cursor.pending = high := by
    rw [eq]; exact (congrArg (· ++ high) empty).trans ByteArray.empty_append
  obtain ⟨rows,au⟩ := run.auth
  have atEnd : At L v 336 req.cursor.st := by rw [eq]; exact endFold.state
  have size : (digestBytes req.cursor.st).size = 32 := req.cursor.st.size_toArray
  have cap : (digestBytes req.cursor.st ++ req.cursor.pending).size ≤ queryCap := by
    rw [ByteArray.size_append,size,pen,len]; decide
  obtain ⟨t,hist,tr⟩ := atEnd.trail_for (by decide) ver _ cap
  let pair := (digestBytes req.cursor.st ++ req.cursor.pending,req.state)
  have he : History L req.query (pair::t) := .next hist au.mem (nonce_cap req)
  refine ⟨pair::t,⟨he,?_,⟨req.cursor.st,tr⟩,?_⟩,?_⟩
  · rw [List.length_cons,tr.len]; rfl
  · intro pre prev
    exact history_tail prev (history_nonempty hist)
  · simp only [terminalAt,pair,List.head?_cons,Option.getD_some,pen,poly,
      ByteArray.extract_append_right_exact _ _ _ _ size.le,size]
    have slice : high.extract 0 2112 = high := by rw [← len,ByteArray.extract_zero_size]
    exact congrArg (fun x => Array.ofFn fun i : Fin 132 => readE x (16*i.val)) slice

end
end Packed674.Machine.Chain
