import PackedBEEPGridFlow
import PackedPolicy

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

theorem prior_of {d : Digest} {b : ByteArray} (hist : History L (digestBytes d ++ b) t)
    (len : t.length = 32) : Prior L d t := by
  generalize eq : digestBytes d ++ b = y at hist
  cases hist with
  | start => simp at len
  | next past mem _ =>
    have same := (previous_eq eq).1
    subst d
    exact fun _ cap => .next past mem cap

theorem earlier (hist : History pre q (more ++ t)) (len : t.length = 32) :
    ∃ r, History pre r t := by
  induction more generalizing q with
  | nil => exact ⟨q,hist⟩
  | cons p more ih =>
    rw [List.cons_append] at hist
    generalize he : more ++ t = r at hist
    cases hist with
    | start => have := congrArg List.length he; simp [len] at this
    | next past => rw [← he] at past; exact ih past

theorem lookup (len : t.length = 32) (i : Nat) (lt : i < 32) :
    (more ++ t).reverse[i]? = t.reverse[i]? := by
  rw [List.reverse_append,List.getElem?_append_left (by rw [List.length_reverse,len]; exact lt)]

theorem header_read (valid : a.Valid L π) (tr : Trail L (a.tape π) t 32 a.u.st) :
    header (more ++ t) = hdrView P17B (hdrBytesB a.front) := by
  obtain ⟨d,y,get,_⟩ := tr.data 1 (by decide)
  have size : (digestBytes d).size = 32 := d.size_toArray
  rw [header,queryAt,lookup tr.len _ (by decide),get,Option.getD_some,Chain.target,ite_eq_right (by decide)]
  change hdrView P17B (bl ((digestBytes d ++ _).extract 32 872)) = _
  rw [piece,schedule_fit.header]
  change hdrView P17B (bl ((digestBytes d ++ (a.tape π).extract 0 840).extract 32 872)) = _
  rw [valid.view.header,ByteArray.extract_append_right_exact _ _ _ _ size.le,size]
  change hdrView P17B (bl ((a.front.extract 0 840).extract 0 840)) = _
  rw [ByteArray.extract_extract]; rfl

theorem data_read (len : t.length = 32) :
    dataAt pre (more ++ t) 0 = dataAt pre t 0 := by
  unfold dataAt rootAt queryAt
  rw [lookup len _ (by decide)]

theorem draws_read (len : t.length = 32) :
    drawsAt (more ++ t) 2 30 = drawsAt t 2 30 := by
  funext i
  rw [drawsAt,lookup len _ (by omega)]; rfl

theorem seed_read (len : t.length = 32) (size : a.u.pending.size = 96)
    (eq : ∃ b : ByteArray, (more.headD (q,default)).1 = digestBytes a.u.st ++ (a.u.pending ++ b)) :
    seedBuffer ((q,default)::(more.reverse ++ t)) 2 = a.u.pending := by
  obtain ⟨b,hb⟩ := eq
  have hd : (digestBytes a.u.st).size = 32 := a.u.st.size_toArray
  rw [seedBuffer,List.reverse_cons,List.reverse_append,List.reverse_reverse,List.append_assoc,
    List.getElem?_append_right (by rw [List.length_reverse,len]),List.length_reverse,len]
  have first : (((more ++ [(q,default)])[0]?).getD default).1 = (more.headD (q,default)).1 := by
    cases more <;> rfl
  change (((more ++ [(q,default)])[0]?).getD default).1.extract 32 128 = _
  rw [first,hb,ByteArray.extract_append_right_exact _ _ _ _ hd.le,hd]
  change (a.u.pending ++ b).extract 0 96 = _
  rw [ByteArray.extract_append_left_exact _ _ _ _ size.ge,← size,ByteArray.extract_zero_size]

end
end Packed674.BEEP.Grid
