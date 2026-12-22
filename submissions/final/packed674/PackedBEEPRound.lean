import PackedBEEPData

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

structure Round.Layout {n : Nat} (e : Round n) (L : Log) (j : Nat) (c t : Cursor)
    (ss : Array Packed674.Sample) : Prop where
  chain : Machine.Chain L e.segment.query
  finish : Finish L e.segment.query t.st e.segment.draw
  payload : ∃ v nonce : ByteArray, v.size = (10+j)*16 ∧ nonce.size = 8 ∧
    e.segment.query = digestBytes c.st ++ ((c.pending ++ v) ++ nonce) ∧ e.data = BEEP.data ss v

structure StepResult {n : Nat} (e : Round n) (L : Log) (price j : Nat) (c t : Cursor)
    (s z : RState) : Prop where
  seen : e.segment.Observed L price
  layout : e.Layout L j c t s.2.1
  next : z.2.2.2 = [j+1:4]
  pair : z.1 = s.1.push e.pairFE
  checks : e.data.cs = s.2.1.toList
  claim : z.2.2.1.toE2 = e.data.next s.2.2.1.toE2 (e.a.toE2,e.b.toE2)

def Fresh {m : Nat} (e : Round (m+2)) (ss : List Check) :=
  ∃ fresh, ss = e.out ++ fresh ∧
    ∀ i, readIn fresh (packProbes m 1 (fun j => (Fin.tail (Fin.tail e.segment.fields)) (Fin.cast (one_mul _) j)) i)

-- The full fresh check is determined by the previous answer vector
-- and the sixteen pending bytes in the following query.
def Round.fresh {m : Nat} (e : Round (m+2)) (bytes : ByteArray) : Packed674.Sample :=
  let v := Fin.tail (Fin.tail e.segment.draw)
  ⟨val (v 0),List.ofFn (val ∘ Fin.tail v),readE bytes 0⟩

theorem live_round {j m : Nat} (run : Success L (roundStep price s) c out t)
    (ha : Anchored L c.st) (range : s.2.2.2 = [j:4]) (small : j < 3) (hm : 3-j = m+1) :
    ∃ (z : RState) (e : Round (m+2)), out = .yield z ∧ StepResult e L price j c t s z ∧
      Fresh e z.2.1.toList ∧ t.pending.size = 16 ∧
      z.2.1.toList = e.out ++ [e.fresh t.pending] := by
  have nxt : Std.Stream.next? s.2.2.2 = some (j,[j+1:4]) := by
    rw [range]
    interval_cases j <;> rfl
  unfold roundStep at run
  simp only [nxt] at run
  obtain ⟨v,u,hu,run⟩ := success_bind run
  obtain ⟨a,w,hw,run⟩ := success_bind run
  obtain ⟨d,r,hd,run⟩ := success_bind run
  obtain ⟨_,_,len,rfl⟩ := take_ok hu
  obtain ⟨sz,mem,paid,eq,_,_,emp⟩ := group_ok hw
  obtain ⟨md,rfl⟩ := advance_ok hd
  rw [emp,ByteArray.append_empty] at md
  rw [ite_eq_left small] at run
  obtain ⟨f,b,hb,run⟩ := success_bind run
  obtain ⟨x,g,hx,run⟩ := success_bind run
  obtain ⟨y,p,hy,ret⟩ := success_bind run
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  obtain ⟨mf,rfl⟩ := advance_ok hb
  rw [ByteArray.append_empty] at mf
  rw [hm] at hx
  obtain ⟨ds,fin,eg,ex,wx,_⟩ := BEEP.sample rfl hx
  unfold Wire.field at hy
  obtain ⟨bytes,q,hq,ret⟩ := success_bind hy
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  obtain ⟨_,_,size,rfl⟩ := take_ok hq
  let nonce := c.pi.extract (c.k+(10+j)*16) (c.k+(10+j)*16+8)
  let query := digestBytes c.st ++ ((c.pending ++ v) ++ nonce)
  let z : Segment (m+2+2) := ⟨query,consDraw w.st (consDraw d (consDraw f ds))⟩
  let e : Round (m+2) := ⟨data s.2.1 v,z,a,val d,Prod.ext eq.symm rfl⟩
  have endDraw : Finish L query g.st z.draw :=
    finish_cons mem (finish_cons md (finish_cons mf fin))
  refine ⟨_,e,rfl,⟨⟨endDraw.record,paid⟩,⟨ha.extend _,endDraw,
    v,nonce,len,?_,rfl,rfl⟩,rfl,rfl,rfl,update_correct _ _ _ _⟩,?_,?_,?_⟩
  · dsimp only at sz
    unfold nonce
    rw [ByteArray.size_extract]
    omega
  · refine ⟨[{x with target := readE bytes 0}],?_,?_⟩
    · dsimp only
      rw [Array.toList_push,advance_eq]
      rfl
    · exact fresh_probe f ds _ ex wx
  · dsimp only
    rw [ByteArray.size_append,eg,size]; rfl
  · dsimp only
    rw [Array.toList_push,advance_eq,eg,ByteArray.empty_append]
    simp only [Round.fresh,e,z,consDraw,Fin.tail_cons,Fin.cons_zero]
    cases x
    simp only at ex wx
    subst_vars
    rfl

end
end Packed674.BEEP
