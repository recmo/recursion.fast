import PackedBEEPCapture
import PackedDispatch

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced Adaptive
open Machine Machine.Future
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000

def trail (q : ByteArray) (t : Log) : {n : Nat} → Draw n → Log
  | 0,_ => t
  | _+1,x => trail (digestBytes (x 0)) ((q,x 0)::t) (Fin.tail x)

variable {n : Nat} {q p : ByteArray} {L t u : Log} {x y : Draw n} {d : Digest}

theorem trail_length : (trail q t x).length = n + t.length := by
  induction n generalizing q t with
  | zero => rw [trail,zero_add]
  | succ n ih => rw [trail,ih,List.length_cons]; omega

theorem trail_inj (h : trail q t x = trail p u y) : t = u ∧ x = y ∧ (0 < n → q = p) := by
  induction n generalizing q p t u with
  | zero =>
    simp only [trail] at h
    exact ⟨h,funext fun i => Fin.elim0 i,by omega⟩
  | succ n ih =>
    rw [trail,trail] at h
    obtain ⟨heads,tails,_⟩ := ih h
    simp only [List.cons.injEq,Prod.mk.injEq] at heads
    refine ⟨heads.2,?_,fun _ => heads.1.1⟩
    funext i
    cases i using Fin.cases with
    | zero => exact heads.1.2
    | succ i => exact congrFun tails i

def behind (n : Nat) (t : Log) : Segment n × Log :=
  if h : ∃ w : Segment n × Log, trail w.1.query w.2 w.1.draw = t then h.choose
  else (⟨.empty,fun _ => default⟩,[])

theorem behind_trail (s : Segment (n+1)) (t : Log) :
    behind (n+1) (trail s.query t s.draw) = (s,t) := by
  have ex : ∃ w : Segment (n+1) × Log, trail w.1.query w.2 w.1.draw = trail s.query t s.draw :=
    ⟨(s,t),rfl⟩
  rw [behind,dite_eq_left ex]
  obtain ⟨a,b,c⟩ := trail_inj ex.choose_spec
  apply Prod.ext _ a
  exact congrArg₂ Segment.mk (c (by omega)) b

theorem Finish.history (finish : Finish L q d x) (h : History L q t) {buf : ByteArray}
    (cap : (digestBytes d ++ buf).size ≤ queryCap) (pos : 0 < n) :
    History L (digestBytes d ++ buf) (trail q t x) := by
  induction n generalizing q t with
  | zero => omega
  | succ n ih =>
    rw [Finish] at finish
    rw [trail]
    cases n with
    | zero =>
      have eq := finish.2
      rw [Finish] at eq
      rw [trail,← eq]
      exact .next h finish.1 (by rwa [eq])
    | succ n =>
      refine ih finish.2 ?_ (by omega)
      have small : (digestBytes (x 0) ++ ByteArray.empty).size ≤ queryCap := by
        rw [ByteArray.append_empty,show (digestBytes (x 0)).size = 32 from (x 0).size_toArray]
        decide
      simpa only [ByteArray.append_empty] using History.next h finish.1 small

end
end Packed674.BEEP
