import PackedBEEPRound

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive
open Machine.Future Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option maxRecDepth 7000
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section

variable {L : Log} {c t : Cursor} {price : Nat} {s : RState} {out : ForInStep RState}

theorem last_round (run : Success L (roundStep price s) c out t)
    (ha : Anchored L c.st) (range : s.2.2.2 = [3:4]) :
    ∃ (z : RState) (e : Round 0), out = .yield z ∧ StepResult e L price 3 c t s z ∧
      z.2.1.toList = e.out ∧ t.pending = .empty := by
  have nxt : Std.Stream.next? s.2.2.2 = some (3,[3+1:4]) := by rw [range]; rfl
  unfold roundStep at run
  simp only [nxt] at run
  obtain ⟨v,u,hu,run⟩ := success_bind run
  obtain ⟨a,w,hw,run⟩ := success_bind run
  obtain ⟨d,r,hd,run⟩ := success_bind run
  obtain ⟨_,_,len,rfl⟩ := take_ok hu
  obtain ⟨sz,mem,paid,eq,_,_,emp⟩ := group_ok hw
  obtain ⟨md,rfl⟩ := advance_ok hd
  rw [emp,ByteArray.append_empty] at md
  rw [ite_eq_right (by decide : ¬3 < 3)] at run
  obtain ⟨rfl,rfl⟩ := pure_ok run
  let nonce := c.pi.extract (c.k+(10+3)*16) (c.k+(10+3)*16+8)
  let query := digestBytes c.st ++ ((c.pending ++ v) ++ nonce)
  let z : Segment 2 := ⟨query,consDraw w.st (consDraw d Fin.elim0)⟩
  let e : Round 0 := ⟨data s.2.1 v,z,a,val d,Prod.ext eq.symm rfl⟩
  have endDraw : Finish L query d z.draw :=
    finish_cons mem (finish_cons md (show Finish L (digestBytes d) d Fin.elim0 from rfl))
  refine ⟨_,e,rfl,⟨⟨endDraw.record,paid⟩,⟨ha.extend _,endDraw,
    v,nonce,len,?_,rfl,rfl⟩,rfl,rfl,rfl,update_correct _ _ _ _⟩,advance_eq _ _ _ _,rfl⟩
  dsimp only at sz
  unfold nonce
  rw [ByteArray.size_extract]
  omega

theorem Finish.anchor {n : Nat} {q : ByteArray} {d : Digest} {ds : Draw (n+1)}
    (chain : Machine.Chain L q) (h : Finish L q d ds) : Anchored L d := by
  induction n generalizing q with
  | zero =>
    rw [Finish,Finish] at h
    have e : ds 0 = d := by
      have hh := congrArg ByteArray.data h.2
      exact Vector.toArray_injective hh
    exact ⟨_,chain,by rw [← e]; exact h.1⟩
  | succ n ih =>
    rw [Finish] at h
    have a : Anchored L (ds 0) := ⟨q,chain,h.1⟩
    exact ih (by simpa using a.extend ByteArray.empty) h.2

end
end Packed674.BEEP
