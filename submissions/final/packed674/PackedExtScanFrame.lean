import PackedScanLive
import Batteries.Tactic.OpenPrivate
open private Lvm6.Balanced.DomainLog.init_loop from PackedDomainLog
open private Lvm6.Balanced.DomainLog.run_loop from PackedDomainLog

namespace Lvm6.Balanced.DomainLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def AwayFrom (l z : Nat) := regs ≤ z ∧ (z < base l ∨ base l + 2^24 ≤ z)

theorem deposit_frame (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l z : Nat} (hl : l < 3) (free : AwayFrom l z) :
    rd (semXIR I (deposit l) s).M z = rd s.M z := by
  obtain ⟨high,away⟩ := free
  unfold regs at high
  let a := (rd s.M 212).toNat
  have ha : rd s.M 212 = toWord a := by simp [toWord,a]
  let t := semXIR I (.blk (inRange l)) s
  have ht : Inv t.M := inv_sem I (by simp [WF,inRange,Prim.dst]) hs
  have hr : rd t.M = kcEval (inRange l) (rd s.M) :=
    kc_blk_rd (by simp [inRange,Prim.dst]) I s hs.1
  have hf (i : Nat) (hi : i ≠ 219) : rd t.M i = rd s.M i := by
    rw [hr]; simp [inRange,kcEval,kcStep,upd,hi]
  have hc : rd t.M 219 = if a < groups l then 1 else 0 := by
    rw [hr]
    have lim := groups_le l
    simp [inRange,kcEval,kcStep,upd,XOp.eval,BitVec.lt_def,toNat_toWord
      (show groups l < 2^64 by omega),a]
  have branch (r : Nat) (x y : XIR) (v : St) :
      semXIR I (.ite r x y) v = if rd v.M r = 0 then semXIR I y v else semXIR I x v := rfl
  rw [deposit,branch]
  by_cases h : rd s.M 218 = 0
  · rw [ite_eq_left h,semXIR_seq,branch,hc]
    by_cases h' : a < groups l
    · have htz : XB.mem6B ≤ t.M.size := by unfold t; rw [size_sem]; exact hz
      have hw := (put_sem I t ht htz hl (lt_of_lt_of_le h' (groups_le _)) (n := 5)
          le_rfl ((hf _ (by decide)).trans ha)).2 z (by unfold cTmp; omega) (by omega) (by omega)
      simp only [h',ite_true,show (1 : Word) ≠ 0 by decide,ite_false]
      have lim := groups_le l
      rw [hw,ite_eq_right (by unfold slot; omega)]
      exact hf z (by omega)
    · simp only [h',ite_false,ite_true]
      exact hf z (by omega)
  · rw [ite_eq_right h]; rfl

theorem step_frame (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l z : Nat} (hl : l < 3) (free : AwayFrom l z) :
    rd (semXIR I (step l) s).M z = rd s.M z := by
  let v := semXIR I (readGroup l) s
  have hv : Inv v.M := inv_sem I (readGroup_static l).1 hs
  have hz' : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact hz
  rw [step,semXIR_seq,hframe I _ _ (skip_static 5).2.1 z free.1,visit,semXIR_seq,
    deposit_frame I v hv hz' hl free,hframe I _ s (readGroup_static l).2.1 z free.1]

theorem iter_frame (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l z : Nat} (hl : l < 3) (free : AwayFrom l z) (n : Nat) :
    rd (iterL (semXIR I (step l)) 207 n s).M z = rd s.M z := by
  induction n with
  | zero => rfl
  | succ k ih =>
    let t := iterL (semXIR I (step l)) 207 k s
    have hi : Inv t.M := iterL_inv (by decide)
      (fun _ h => inv_sem I (step_static l).1 h) k s hs
    have hsize : XB.mem6B ≤ t.M.size := by
      unfold t
      rw [size_iterL (fun u => size_sem I (step l) u)]
      exact hz
    have h := free.1
    rw [iterL_succ',rd_decS (by unfold regs at h; omega),step_frame I t hi hsize hl free]
    exact ih

theorem scan_frame (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l z : Nat} (hl : l < 3) (free : AwayFrom l z) :
    rd (semXIR I (scan l) s).M z = rd s.M z := by
  obtain ⟨hw,hsize,_,hslot⟩ := Lvm6.Balanced.DomainLog.init_loop I s start start_static.1 start_static.2.1 hs hz z free.1
  rw [scan,Lvm6.Balanced.DomainLog.run_loop I s start (step l) _ rfl]
  exact (iter_frame I _ hw hsize hl free _).trans hslot

end Lvm6.Balanced.DomainLog
