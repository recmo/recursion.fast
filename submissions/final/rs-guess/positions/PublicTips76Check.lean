import PrivateChain
import FrontBatch76Ends

namespace Packed674.Columns14.PublicTips
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

open Machine
open _root_.Trial.Entry (firstAnswer follow ChainEnds.bytes_size ChainEnds.bytes_exact)

def ticketWord : Nat := denseBase+2060

def hasQuery (m : Mem) (q : ByteArray) : Prop :=
  ∀ i < 4, rd m (ticketWord+i) = (packBytes q.data.toList).getD i 0

def readM (d pos : Nat) : XIR := .seq (.blk [.const rA (toWord pos)]) (.load d rA)

theorem readM_sem (I : Array Word) (st : St) (hs : regs ≤ st.M.size) {d pos : ℕ} (hd : d < regs)
    (hp : pos < 2 ^ 64) (hr : regs ≤ pos) :
    rd (semXIR I (readM d pos) st).M = upd (upd (rd st.M) rA (toWord pos)) d (rd st.M pos) ∧
      regs ≤ (semXIR I (readM d pos) st).M.size := by
  refine ⟨?_, by rw [size_sem]; exact hs⟩
  have hA : rA < st.M.size := by simp only [rA, regs] at hs ⊢; omega
  have e1 : rd (runPrims [.const rA (toWord pos)] st.M) =
      upd (rd st.M) rA (toWord pos) :=
    rd_run_kcStep st.M (.const rA (toWord pos)) hA
  show rd (Prim.run (runPrims [.const rA (toWord pos)] st.M) (.const d
    (rd (runPrims [.const rA (toWord pos)] st.M)
      (rd (runPrims [.const rA (toWord pos)] st.M) rA).toNat))) = _
  rw [rd_run_kcStep _ _ (by simp only [size_runPrims, Prim.dst]; omega),e1]
  have ha : pos ≠ rA := by simp only [rA,regs] at hr ⊢; omega
  simp [upd,toNat_toWord hp,ha]
  rfl

def checkLength : XIR :=
  .seq (.input 210 209) (.blk [.const 212 (toWord 32), .op .xor 212 210 212])

def lane (i : Nat) : XIR :=
  .seq (.blk [.const 210 (toWord (1+i)), .op .add 210 209 210])
    (.seq (.input 210 210) (.seq (readM 211 (ticketWord+i))
      (.blk [.op .xor 210 210 211, .op .or 212 212 210])))

def check : Nat → XIR
  | 0 => checkLength
  | n+1 => .seq (check n) (lane n)

def saveAddr : XIR :=
  .ite 212 (.blk []) (.blk [.const 221 (toWord 5), .op .add 221 209 221])

def visit : XIR := .seq (check 4) saveAddr

theorem visit_static : WF visit ∧ Lo visit ∧ NoLoopT visit ∧
    ¬ Writes visit 207 ∧ ¬ Writes visit 209 ∧ hasOut visit = false ∧
    sizeIR visit = 67 ∧ ∀ t, cost visit t = 66 := by
  simp [visit,check,checkLength,lane,saveAddr,readM,WF,Lo,NoLoopT,Writes,hasOut,
    sizeIR,cost,blkSteps,Prim.dst,regs,rA]

def pass (I : Array Word) (q : ByteArray) (p n : Nat) : Prop :=
  I.getD (toWord p).toNat 0 = toWord 32 ∧
  ∀ i < n, I.getD (toWord (p+(1+i))).toNat 0 = (packBytes q.data.toList).getD i 0

theorem check_static (n : Nat) : WF (check n) ∧
    ¬ Writes (check n) 209 ∧ ¬ Writes (check n) 221 := by
  induction n with
  | zero => simp [check,checkLength,WF,Writes,Prim.dst]
  | succ n ih =>
    simp [check,lane,readM,WF,Writes,Prim.dst,rA,ih.1,ih.2.1,ih.2.2]

theorem lowTicket (i : Nat) : regs ≤ ticketWord+i :=
  (by decide : regs ≤ ticketWord).trans (Nat.le_add_right ..)

theorem lane_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size)
    {p : Nat} (hp : rd s.M 209 = toWord p) {i : Nat} (hi : i < 4) :
    rd (semXIR I (lane i) s).M 212 = 0 ↔ rd s.M 212 = 0 ∧
      I.getD (toWord (p+(1+i))).toNat 0 = rd s.M (ticketWord+i) := by
  let a : List Prim := [.const 210 (toWord (1+i)), .op .add 210 209 210]
  let u := semXIR I (.blk a) s
  let v := semXIR I (.input 210 210) u
  have hu : regs ≤ u.M.size := by unfold u; rw [size_sem]; exact hs
  have hv : regs ≤ v.M.size := by unfold v; rw [size_sem]; exact hu
  have hv' : rd v.M = upd (rd u.M) 210 (I.getD (rd u.M 210).toNat 0) := by
    change rd (Prim.run u.M (.const 210 (I.getD (rd u.M 210).toNat 0))) = _
    exact rd_run_kcStep u.M (.const 210 (I.getD (rd u.M 210).toNat 0)) (by simp [Prim.dst]; unfold regs at hu; omega)
  have ha : ticketWord+i < 2^64 := by
    have := (by decide : ticketWord + 4 < 2^64)
    omega
  obtain ⟨e,z⟩ := readM_sem I v hv (d := 211) (by decide) ha (lowTicket i)
  have f : rd v.M (ticketWord+i) = rd s.M (ticketWord+i) :=
    hframe I (.seq (.blk a) (.input 210 210)) s (by simp [Lo,a,Prim.dst,regs]) _ (lowTicket i)
  rw [lane,semXIR_seq,semXIR_seq,semXIR_seq,kc_blk_rd (by simp [Prim.dst]) I _ z,e,f,hv']
  unfold u
  rw [kc_blk_rd (by simp [a,Prim.dst]) I s hs]
  simp [a,kcEval,kcStep,upd,rA,XOp.eval,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff,hp,toWord_add]

theorem check_lo (n : Nat) : Lo (check n) := by
  induction n <;> simp_all [check,checkLength,lane,readM,Lo,Prim.dst,rA,regs]

theorem check_sem (I : Array Word) (s : St) (hs : Inv s.M) {p : Nat}
    (hp : rd s.M 209 = toWord p) {q : ByteArray} (input : hasQuery s.M q) {n : Nat} (hn : n ≤ 4) :
    rd (semXIR I (check n) s).M 212 = 0 ↔ pass I q p n := by
  induction n with
  | zero =>
    let u := semXIR I (.input 210 209) s
    have hu : regs ≤ u.M.size := by unfold u; rw [size_sem]; exact hs.1
    have he : rd u.M = upd (rd s.M) 210 (I.getD (toWord p).toNat 0) := by
      rw [← hp]
      change rd (Prim.run s.M (.const 210 (I.getD (rd s.M 209).toNat 0))) = _
      exact rd_run_kcStep s.M (.const 210 (I.getD (rd s.M 209).toNat 0)) (by simp [Prim.dst]; exact lt_of_lt_of_le (by decide : 210 < regs) hs.1)
    rw [check,checkLength,semXIR_seq,kc_blk_rd (by simp [Prim.dst]) I _ hu,he]
    simp [pass,kcEval,kcStep,upd,XOp.eval,BitVec.xor_eq_zero_iff]
  | succ i ih =>
    obtain ⟨wf,nw,_⟩ := check_static i
    have e := (frame I _ s wf hs 209 (by decide) nw).trans hp
    rw [check,semXIR_seq,lane_sem I _ (inv_sem I wf hs).1 e hn,ih (by omega)]
    rw [hframe I (check i) s (check_lo i) _ (lowTicket i),input i hn]
    simp only [pass,Nat.forall_lt_succ_right,and_assoc]

theorem visit_sem (I : Array Word) (s : St) (hs : Inv s.M)
    {p : Nat} (hp : rd s.M 209 = toWord p) {q : ByteArray} (input : hasQuery s.M q) :
    let t := semXIR I visit s
    (pass I q p 4 → rd t.M 221 = toWord (p+5)) ∧ (¬ pass I q p 4 → rd t.M 221 = rd s.M 221) := by
  let u := semXIR I (check 4) s
  obtain ⟨wf,nw,nx⟩ := check_static 4
  have e := (frame I _ s wf hs 209 (by decide) nw).trans hp
  have z := (inv_sem I wf hs).1
  have h := check_sem I s hs hp input (n := 4) le_rfl
  dsimp only [visit,saveAddr,semXIR_seq]
  rw [semXIR]
  constructor
  · intro ok
    rw [ite_eq_left (h.mpr ok),kc_blk_rd (by simp [Prim.dst]) I _ z]
    simp [kcEval,kcStep,upd,XOp.eval,e,toWord_add]
  · intro no
    rw [ite_eq_right (mt h.mp no)]
    have fr := frame I (check 4) s wf hs 221 (by decide) nx
    have nop (w : St) : semXIR I (.blk []) w = w := rfl
    rw [nop]
    exact fr

end Packed674.Columns14.PublicTips
