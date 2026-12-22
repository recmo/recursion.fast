import PackedBEEPGridChunks

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V
open Machine Machine.Future
open LeanVM.Protocol.Compile hiding Proof Bytes Word
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

variable {L t : Log} {raw : ByteArray} {s z : NS} {n : Nat}

def Prior (L : Log) (d : Digest) (t : Log) :=
  ∀ buf : ByteArray, (digestBytes d ++ buf).size ≤ queryCap → History L (digestBytes d ++ buf) t

theorem Trace.spell (h : Trace L raw s z (List.replicate (n+1) 0)) (pre : Prior L s.st t) :
    ∃ (x : Draw (n+1)) (tail : Log),
      let xs := (query s,x 0)::tail
      History L (query s) t ∧ Recorded L (query s) x ∧ xs.length = n+1 ∧
      xs.map Prod.snd = List.ofFn x ∧
      evs raw z = evs raw s ++ phaseSamples (chalOf ∘ x) ∧
      z.buf = .empty ∧ Prior L z.st (xs.reverse ++ t) := by
  induction n generalizing s t with
  | zero =>
    rw [List.replicate_succ] at h
    cases h with
    | rd nz => exact (nz rfl).elim
    | @draw a b d ws cap mem next =>
      cases next
      have hist := pre _ cap
      refine ⟨fun _ => d,[],hist,⟨mem,trivial⟩,rfl,?_,?_,rfl,fun _ e => .next hist mem e⟩
      · simp [List.ofFn_succ]
      · simp [evs,pushDraw,phaseEvent,phaseSamples,List.ofFn_succ]
  | succ n ih =>
    rw [List.replicate_succ] at h
    cases h with
    | rd nz => exact (nz rfl).elim
    | @draw a b d ws cap mem next =>
      have hist := pre _ cap
      have before : Prior L d ((query s,d)::t) := fun _ e => .next hist mem e
      obtain ⟨y,tail,_,seen,len,vals,eq,empty,prior⟩ := ih next before
      let x : Draw (n+2) := Fin.cons d y
      let ys : Log := (query (pushDraw s d),y 0)::tail
      have h0 : x 0 = d := rfl
      have hy : Fin.tail x = y := by funext i; simp [x,Fin.tail]
      have hq : query (pushDraw s d) = digestBytes d := ByteArray.append_empty
      refine ⟨x,ys,hist,?_,?_,?_,?_,empty,?_⟩
      · rw [Recorded,h0,hy,← hq]; exact ⟨mem,seen⟩
      · exact congrArg Nat.succ len
      · rw [List.map_cons,show ys.map Prod.snd = _ from vals,List.ofFn_succ]
        simp [x]
      · rw [eq]
        simp [evs,pushDraw,phaseEvent,phaseSamples,List.ofFn_succ,x,List.append_assoc]
      · rw [List.reverse_cons,List.append_assoc,h0]
        exact prior

end Packed674.BEEP.Grid
