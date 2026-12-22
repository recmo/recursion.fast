import PackedHistoryFront
import PackedBEEPFrontBound

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
open Lvm6.Subfield32.Fast
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
open scoped Classical

variable {v w π ρ front other : Proof} {p q : Nat} {t L R : Log} {s d : Digest}

theorem Trail.seen (a : Trail L v t p s) {i : Nat} (hi : i < p) {x : Digest}
    (h : At L v (i+1) x) : Seen t x := by
  obtain ⟨z,u,g,hz⟩ := a.data i hi
  have eq : u = x := Option.some.inj (hz.symm.trans h.answer)
  subst u
  exact ⟨_,List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨i,g⟩)⟩

structure FrontData (t : Log) (p : Nat) (cl : FClaim) : Prop where
  source : ∃ (L : Log) (v π front : Proof) (s : Digest) (u : Wire.Cursor) (last : NS) (dot : Dot7),
    Trail L v t p s ∧ View π front v ∧ (∃ q, History L q t) ∧ ¬ FullBad L ∧
    At L v 32 u.st ∧ u.pending = π.extract 6264 6360 ∧ At L v 213 last.st ∧
    (∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Front.schedule (Front.startState u) k).runLog L = some true) ∧
    BEEP.frontWitness (hdrView P17B (hdrBytesB front)) front last.acc.reverse = some ((cl,dot),[])

theorem FrontData.unique {x y : FClaim} (a : FrontData t p x) (b : FrontData t p y)
    (hi : 213 ≤ p) : x = y := by
  obtain ⟨L,v,π,front,s,u,last,dot,tr,view,⟨q,h⟩,clean,initialFact,buf,stop,drive,read⟩ := a.source
  obtain ⟨R,w,ρ,other,d,j,z,dt,ts,vs,⟨r,g⟩,ok,start,bj,fin,drv,res⟩ := b.source
  have same := tr.front_eq ts view vs hi
  subst other
  have seed := tr.state ts (by omega) initialFact start
  have pre := tr.prefix ts 213 hi (by decide)
  rw [schedule_fit.mix] at pre
  change v.extract 0 7392 = w.extract 0 7392 at pre
  have msg : u.pending = j.pending := by
    rw [buf,bj,← view.seed 6264 6360 (by decide) (by decide) (by decide),
      ← vs.seed 6264 6360 (by decide) (by decide) (by decide)]
    have eq := congrArg (fun z : Proof => z.extract 880 976) pre
    simpa only [ByteArray.extract_extract,Nat.zero_add,Nat.min_eq_right (by decide : 976 ≤ 7392),
      Nat.min_eq_left (by decide : 976 ≤ 7392)] using eq
  have beginEq : Front.startState u = Front.startState j := by rw [Front.startState,Front.startState,seed,msg]
  have left := (Front.drive_replay front h clean (tr.seen hi stop) drive).2
  have right := (Front.drive_replay front g ok (ts.seen hi fin) drv).2
  let k := fun z : NS => OProg.ret (decide (z = last))
  have eq := left k
  rw [beginEq,right] at eq
  simp [k,OProg.runLog] at eq
  subst z
  rw [read,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at res
  exact res.1.1

end Packed674.Machine.Chain
