import PackedBEEPGridLookup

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

attribute [local irreducible] BEEP.select rowsBefore stackPacked stackOf
theorem selected_read (valid : a.Valid L π) (roots : Packet.Roots a L)
    (tr : Trail L (a.tape π) t 32 a.u.st)
    (eq : L = pre ++ tail) (hist : History pre q (more.reverse ++ t))
    (msg : ∃ b : ByteArray, (more.headD (q,default)).1 = digestBytes a.u.st ++ (a.u.pending ++ b)) :
    selected u pre (more.reverse ++ t) q =
      stackOf (stackPacked ((roots.inputs u).message 0 a.exec.first.block)) := by
  obtain ⟨r,hist₀⟩ := earlier hist tr.len
  have data := tr.dataAt valid.clean (by decide) valid.seeded valid.before eq hist₀ roots.first rfl
  have len := (Wire.seed_run valid.seed valid.anchored).2.2.2
  obtain ⟨seg,_,_,_,fin,samples,_⟩ := seed_capture valid.seed valid.anchored
  have draws := tr.drawsAt valid.clean fin valid.before (by decide)
  have ss : samplesAt ((q,default)::(more.reverse ++ t)) 2 = a.initial.2 := by
    have ds := draws_read (more := (q,default)::more.reverse) tr.len
    change drawsAt ((q,default)::(more.reverse ++ t)) 2 30 = _ at ds
    rw [samplesAt,seed_read tr.len len msg,ds,draws,samples]
  obtain ⟨_,_,folded,_⟩ := valid.run.first.fold
  rw [selected,Chain.messageAt,show seedIndex 0 = 2 from rfl,ss,Inputs.message,folded.input]
  have same := data_read (pre := pre) (more := (q,default)::more.reverse) tr.len
  change dataAt pre ((q,default)::(more.reverse ++ t)) 0 = _ at same
  rw [same,data]
  rfl

variable {s : Stack} {x : Hdr} {r : Routing u}

attribute [local irreducible] groups parse selected header
theorem starts (valid : a.Valid L π) (roots : Packet.Roots a L)
    (tr : Trail L (a.tape π) t 32 a.u.st) (route : r.grid = dispatch u)
    (i : Fin (maskLimit u))
    (hx : x = hdrView P17B (hdrBytesB a.front))
    (hs : s = stackOf (stackPacked ((roots.inputs u).message 0 a.exec.first.block)))
    (low : IsLowB s) (st : PhB.StaticB (iBdep x).Ti0 (iBdep x).Ti1 (iBdep x).acc) :
    Fixed (r.issue i) (sampleTest (gridSpec x s low st)) L t groups [] (Front.startState a.u) := by
  intro more y prefixLog suffix eq hist msg lt
  rw [draws] at lt
  have free := no_charge (more.reverse ++ t).length
    (by rw [List.length_append,List.length_reverse,tr.len]; omega)
    (by rw [List.length_append,List.length_reverse,tr.len]; omega)
  have len := (Wire.seed_run valid.seed valid.anchored).2.2.2
  have hdrop : (more.reverse ++ t).reverse.drop 32 = more := by
    rw [List.reverse_append,List.reverse_reverse]
    exact (show t.reverse.length = 32 from (List.length_reverse.trans tr.len)) ▸ List.drop_left
  rw [Routing.issue,dite_eq_right free,route,dispatch,hdrop,header_read valid tr,← hx,
    selected_read valid roots tr eq hist msg,← hs,choose,dite_eq_left st,dite_eq_left low,
    show (Front.startState a.u).buf.size = 96 from len]

end
end Packed674.BEEP.Grid
