import PackedCoefficients
import Subfield32Frame
import Subfield32NTT

-- Adapted from #901 CombinedCert by ext_transform.py.
namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open RowFold (horner horner_sum)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- The decoder stores coefficients in ascending order. Walk backwards
from the end, multiplying by the current grid point in register 185. -/
def startEval (p n : Nat) : XIR := .blk [
  .const 32 0, .const 33 (toWord (p+n)), .const 35 (toWord n)]
def stepOps : List SOp := [.op .sub 33 33 cOne, .ld 34 33, .mul 32 32 185, .op .xor 32 32 34]
def scalarEval (p n : Nat) : XIR :=
  .seq (startEval p n) (.loopK 36 35 (toWord n) (sIR stepOps))

theorem step_ok : ∀ o ∈ stepOps, o.Ok := by simp [stepOps,SOp.Ok,Trk,cOne,regs]

theorem scalar_static (p n : Nat) (hn : n < 2^64) :
    WF (scalarEval p n) ∧ NoLoopT (scalarEval p n) ∧ hasOut (scalarEval p n) = false ∧
    sizeIR (scalarEval p n) = 38 ∧ (∀ t, cost (scalarEval p n) t = 14+24*n) ∧
    ∀ z, 36 < z → ¬ Writes (scalarEval p n) z := by
  have hf (z : Nat) (hz : 34 < z) : ¬ Writes (sIR stepOps) z := by
    simp [writes_sIR_iff,stepOps,SOp.Wr,SOp.dst,SOp.isMul]; omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [scalarEval,startEval,WF,Prim.dst,wf_sIR _ step_ok,hf 36 (by decide),cTmp,regs]
  · simp [scalarEval,startEval,NoLoopT,noLoopT_sIR]
  · simp [scalarEval,startEval,hasOut,hasOut_sIR]
  · simp [scalarEval,startEval,sizeIR,sizeIR_sIR,stepOps,sSize,blkSteps]
  · intro t; simp [scalarEval,startEval,cost,cost_sIR,stepOps,sCost,blkSteps,toNat_toWord hn]; omega
  · intro z hz; simp [scalarEval,startEval,Writes,Prim.dst,cTmp,hf z (by omega)]; omega

theorem scalar_step (I : Array Word) (s : St) (hs : Inv s.M) {a : Nat}
    (hp : rd s.M 33 = toWord (a+1)) (hl : regs ≤ a) (hb : a+1 < 2^64) :
    let t := semXIR I (sIR stepOps) s
    Inv t.M ∧ rd t.M 33 = toWord a ∧ rd t.M 185 = rd s.M 185 ∧
    rdK t.M 32 = rdK s.M 32 * rdK s.M 185 + rdK s.M a ∧
    ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  have hone : rd s.M cOne = toWord 1 := hs.2 0 (by decide)
  have sub : XOp.sub.eval (toWord (a+1)) (toWord 1) = toWord a := sub_toWord hb (by omega)
  have ht := toNat_toWord (by omega : a < 2^64)
  have ld : sLd (rd s.M) stepOps (rd s.M) := by
    simp [stepOps,sLd,SOp.LdOk,SOp.step,hp,hone,sub,ht,hl]
  obtain ⟨hr,hf,hi,_⟩ := sIR_sem I _ _ s _ hs step_ok (fun _ _ => rfl) (fun _ _ => rfl) ld
  refine ⟨hi,?_,?_,?_,hf⟩
  · rw [hr 33 (by simp [Trk,regs])]; simp [stepOps,sRun,SOp.step,hp,hone,sub]
  · rw [hr 185 (by simp [Trk,regs])]; simp [stepOps,sRun,SOp.step]
  · unfold Lvm.X.rdK
    rw [hr 32 (by simp [Trk,regs])]
    simp [stepOps,sRun,SOp.step,hp,hone,sub,ht,eval_xor,wK_xor,mulKW_spec]

def Evaluating (p n : Nat) (M : Mem) (j : Nat) (v : St) : Prop :=
  Inv v.M ∧ rd v.M 33 = toWord (p+n-j) ∧ rd v.M 185 = rd M 185 ∧
  rdK v.M 32 = horner (fun i => rdK M (p+(n-1-i))) (rdK M 185) j ∧
  ∀ z, regs ≤ z → rd v.M z = rd M z

theorem eval_step (p n : Nat) (M : Mem) (I : Array Word) (hl : regs ≤ p) (hb : p+n < 2^64)
    (j : Nat) (v : St) (hj : j < n) (h : Evaluating p n M j v) :
    Evaluating p n M (j+1) (decS 36 (semXIR I (sIR stepOps) v)) := by
  obtain ⟨hi,hp,hx,he,hf⟩ := h
  rw [show p+n-j = p+(n-1-j)+1 by omega] at hp
  obtain ⟨ht,ha,hg,hk,hw⟩ := scalar_step I v hi hp (by omega) (by omega)
  refine ⟨inv_decS ht (by decide),?_,(rd_decS (by decide) _).trans (hg.trans hx),?_,?_⟩
  · rw [rd_decS (by decide),ha,show p+n-(j+1) = p+(n-1-j) by omega]
  · refine (congrArg wK (rd_decS (by decide : 36 ≠ 32) _)).trans (hk.trans ?_)
    rw [he,show rdK v.M 185 = rdK M 185 from congrArg wK hx,
      show rdK v.M (p+(n-1-j)) = rdK M (p+(n-1-j)) from congrArg wK (hf _ (by omega)),horner]
  · intro z hz
    exact (rd_decS (by unfold regs at hz; omega) _).trans ((hw z hz).trans (hf z hz))

theorem eval_entry (p n : Nat) (M : Mem) (a : St) (ha : Inv a.M)
    (h : rd a.M 32 = 0 ∧ rd a.M 33 = toWord (p+n) ∧ ∀ z, 35 < z → rd a.M z = rd M z) :
    Evaluating p n M 0 ⟨entryK 36 35 (toWord n) a.M,a.o⟩ := by
  refine ⟨inv_entryK ha (by decide),?_,?_,?_,?_⟩
  · rw [entryK_frame _ (by decide) (by decide)]; exact h.2.1
  · rw [entryK_frame _ (by decide) (by decide)]; exact h.2.2 _ (by decide)
  · rw [Lvm.X.rdK,entryK_frame _ (by decide) (by decide),h.1,horner]; rfl
  · intro z hz
    unfold regs at hz
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact h.2.2 z (by omega)

theorem scalar_sem (p n : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    (hl : regs ≤ p) (hb : p+n < 2^64) (P : K[X]) (hd : P.natDegree < n)
    (hc : ∀ j < n, rdK s.M (p+j) = P.coeff j) :
    let t := semXIR I (scalarEval p n) s
    Inv t.M ∧ rdK t.M 32 = P.eval (rdK s.M 185) ∧ ∀ z, 36 < z → rd t.M z = rd s.M z := by
  let a := semXIR I (startEval p n) s
  have ha : Inv a.M := inv_sem I (by simp [startEval,WF,Prim.dst]) hs
  have h : rd a.M 35 = toWord n ∧ rd a.M 32 = 0 ∧ rd a.M 33 = toWord (p+n) ∧
      ∀ z, 35 < z → rd a.M z = rd s.M z := by
    unfold a startEval
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z hz; simp [show z ≠ 32 by omega,show z ≠ 33 by omega,show z ≠ 35 by omega]
  have hn : n < 2^64 := by omega
  obtain ⟨ht,_,_,he,hf⟩ := loopK_run I (c := 36) (n := 35) (sIR stepOps) (Evaluating p n s.M)
    a ha (by decide) (by decide) (by decide) h.1 hn (eval_entry p n s.M a ha h.2)
    (eval_step p n s.M I hl hb)
  refine ⟨ht,he.trans ?_,?_⟩
  · rw [horner_sum,eval_eq_sum_range' hd]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show n-1-(n-1-i) = i by omega,hc i this]
  · intro z hz
    by_cases hr : z < regs
    · obtain ⟨hw,_,_,_,_,hk⟩ := scalar_static p n hn
      exact frame I _ s hw hs z hr (hk z hz)
    · exact hf z (by omega)

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open Lvm6.Subfield32.Machine Lvm6.Subfield32
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def encodedEval (p n : Nat) : XIR := .seq (copyPoint 185 186) (scalarEval p n)

theorem basis_fixed (d : Nat) : ∀ gs, NoLoopT (basisCode d gs)
  | [] => by simp [basisCode,NoLoopT]
  | g::gs => by simp [basisCode,NoLoopT,basis_fixed d gs]

theorem encoded_static (p n : Nat) (hn : n < 2^64) :
    WF (encodedEval p n) ∧ NoLoopT (encodedEval p n) ∧ hasOut (encodedEval p n) = false ∧
    sizeIR (encodedEval p n) = 1914 ∧ (∀ t, cost (encodedEval p n) t = 1890+24*n) ∧
    ∀ z, 185 < z → ¬ Writes (encodedEval p n) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := scalar_static p n hn
  have count : gates.length = 156 := by decide
  refine ⟨⟨copyPoint_wf _ _ (by decide),hw⟩,?_,?_,?_,?_,?_⟩
  · simp [encodedEval,copyPoint,NoLoopT,basis_fixed,hl]
  · simp [encodedEval,copyPoint,hasOut,Lvm6.Subfield32.Frame.basis_free,ho]
  · simp [encodedEval,copyPoint,sizeIR,blkSteps,basis_size,count,hz]
  · intro t; simp [encodedEval,copyPoint,cost,blkSteps,basis_cost,count,hc]; omega
  · intro z hh
    refine not_or.mpr ⟨?_,hf z (by omega)⟩
    simp [copyPoint,Writes,Prim.dst,basis_no_write 185 z (by omega) (by omega) (by omega)]
    omega

theorem encoded_sem (p n : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    (hl : regs ≤ p) (hb : p+n < 2^64) (P : K[X]) (hd : P.natDegree < n)
    (hc : ∀ j < n, rdK s.M (p+j) = P.coeff j) :
    let t := semXIR I (encodedEval p n) s
    Inv t.M ∧ rdK t.M 32 = P.eval (Lvm6.Subfield32.point (rd s.M 186).toNat) ∧
    ∀ z, 185 < z → rd t.M z = rd s.M z := by
  let a := semXIR I (copyPoint 185 186) s
  have ha : Inv a.M := inv_sem I (copyPoint_wf _ _ (by decide)) hs
  have hf (z : Nat) (h : 185 < z) : rd a.M z = rd s.M z :=
    copyPoint_frame _ _ _ (by decide) (by decide) (.inr (by omega)) (by omega) I s hs
  have pt : rdK a.M 185 = Lvm6.Subfield32.point (rd s.M 186).toNat :=
    congrArg wK (copyPoint_eq 185 186 (by decide) (by decide) I s hs)
  have hc' (j : Nat) (hj : j < n) : rdK a.M (p+j) = P.coeff j :=
    (congrArg wK (hf _ (by unfold regs at hl; omega))).trans (hc j hj)
  obtain ⟨hi,he,hg⟩ := scalar_sem p n I a ha hl hb P hd hc'
  rw [pt] at he
  rw [encodedEval,semXIR_seq]
  exact ⟨hi,he,fun z hz => (hg z (by omega)).trans (hf z hz)⟩

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Save the evaluation, advance the output pointer and move to the next grid point. -/
def gridStore : XIR := .seq (.store 187 32) (.seq (Samples.inc 187) (Samples.inc 186))

theorem gridStore_static :
    WF gridStore ∧ NoLoopT gridStore ∧ hasOut gridStore = false ∧ sizeIR gridStore = 9 ∧
    (∀ t, cost gridStore t = 8) ∧ ∀ z, 187 < z → ¬ Writes gridStore z := by
  simp [gridStore,Samples.inc,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,Writes,cTmp]
  intro z hz; omega

theorem gridStore_sem (I : Array Word) (s : St) (hs : Inv s.M) {q i : Nat}
    (hq : rd s.M 187 = toWord q) (hi : rd s.M 186 = toWord i)
    (hl : regs ≤ q) (hb : q < 2^64) (hz : q < s.M.size) :
    let t := semXIR I gridStore s
    Inv t.M ∧ rd t.M 187 = toWord (q+1) ∧ rd t.M 186 = toWord (i+1) ∧
    rdK t.M q = rdK s.M 32 ∧ ∀ z, 187 < z → z ≠ q → rd t.M z = rd s.M z := by
  let a := semXIR I (.store 187 32) s
  let b := semXIR I (Samples.inc 187) a
  obtain ⟨ea,fa,ia⟩ := store_sem I s hs (v := 32) (by decide) (by decide) hq hl hb hz
  unfold regs at hl
  have ptr : rd a.M 187 = toWord q := (fa 187 (by omega) (by decide)).trans hq
  obtain ⟨ib,eb,fb⟩ := Samples.inc_sem I a ia (by decide) (by decide) ptr
  have idx : rd b.M 186 = toWord i :=
    (fb 186 (by decide)).trans ((fa 186 (by omega) (by decide)).trans hi)
  obtain ⟨it,et,ft⟩ := Samples.inc_sem I b ib (by decide) (by decide) idx
  dsimp only [gridStore,semXIR_seq]
  refine ⟨it,(ft 187 (by decide)).trans eb,et,?_,?_⟩
  · exact congrArg wK ((ft q (by omega)).trans ((fb q (by omega)).trans ea))
  · intro z h1 h2
    exact (ft z (by omega)).trans ((fb z (by omega)).trans (fa z h2 (by unfold cTmp; omega)))

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def openGrid (A m : Nat) : XIR := .blk [
  .const 186 (toWord 0),.const 187 (toWord A),.const 188 (toWord m)]
def evaluatePoint (p n : Nat) := XIR.seq (encodedEval p n) gridStore
def grid (p n A m : Nat) : XIR :=
  .seq (openGrid A m) (.loopK 189 188 (toWord m) (evaluatePoint p n))

theorem grid_static (p n A m : Nat) (hn : n < 2^64) (hm : m < 2^64) :
    WF (grid p n A m) ∧ NoLoopT (grid p n A m) ∧ hasOut (grid p n A m) = false ∧
    sizeIR (grid p n A m) = 1941 ∧ (∀ t, cost (grid p n A m) t = 14+m*(1902+24*n)) ∧
    ∀ z, 189 < z → ¬ Writes (grid p n A m) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := encoded_static p n hn
  obtain ⟨aw,al,ao,az,ac,af⟩ := gridStore_static
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [grid,openGrid,evaluatePoint,WF,Prim.dst,hw,aw,Writes,hf 189 (by decide),af 189 (by decide),cTmp,regs]
  · simp [grid,openGrid,evaluatePoint,NoLoopT,hl,al]
  · simp [grid,openGrid,evaluatePoint,hasOut,ho,ao]
  · simp [grid,openGrid,evaluatePoint,sizeIR,blkSteps,hz,az]
  · intro t; simp [grid,openGrid,evaluatePoint,cost,blkSteps,hc,ac,toNat_toWord hm]; ring
  · intro z hz'; simp [grid,openGrid,evaluatePoint,Writes,cTmp,Prim.dst,hf z (by omega),af z (by omega)]; omega

structure GridState (A : Nat) (P : K[X]) (M : Mem) (i : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  point : rd s.M 186 = toWord i
  cursor : rd s.M 187 = toWord (A+i)
  output : ∀ j < i, rdK s.M (A+j) = P.eval (Lvm6.Subfield32.point j)
  keep : ∀ z, 189 < z → (z < A ∨ A+i ≤ z) → rd s.M z = rd M z

theorem grid_entry (A m : Nat) (P : K[X]) (M : Mem) (a : St) (ha : Inv a.M)
    (size : a.M.size = M.size) (hp : rd a.M 186 = toWord 0) (hc : rd a.M 187 = toWord A)
    (hf : ∀ z, 189 < z → rd a.M z = rd M z) :
    GridState A P M 0 ⟨entryK 189 188 (toWord m) a.M,a.o⟩ := by
  refine ⟨inv_entryK ha (by decide),?_,?_,?_,fun _ hj => False.elim (by omega),?_⟩
  · simp only [size_entryK,size]
  · rw [entryK_frame _ (by decide) (by decide)]; exact hp
  · rw [entryK_frame _ (by decide) (by decide)]; exact hc
  · intro z hz _
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]; exact hf z hz

theorem grid_step (p n A m : Nat) (P : K[X]) (M : Mem) (I : Array Word)
    (hl : regs ≤ p) (hp : p+n ≤ A) (hb : A+m < 2^64) (hz : A+m ≤ M.size)
    (hd : P.natDegree < n) (hc : ∀ j < n, rdK M (p+j) = P.coeff j)
    (i : Nat) (s : St) (hi : i < m) (h : GridState A P M i s) :
    GridState A P M (i+1) (decS 189 (semXIR I (evaluatePoint p n) s)) := by
  let a := semXIR I (encodedEval p n) s
  have coeff (j : Nat) (hj : j < n) : rdK s.M (p+j) = P.coeff j :=
    (congrArg wK (h.keep (p+j) (by unfold regs at hl; omega) (.inl (by omega)))).trans (hc j hj)
  obtain ⟨ha,he,hf⟩ := encoded_sem p n I s h.inv hl (by omega) P hd coeff
  have size : a.M.size = M.size := (size_sem I (encodedEval p n) s).trans h.size
  obtain ⟨ht,hq,hx,hv,hg⟩ := gridStore_sem I a ha ((hf 187 (by decide)).trans h.cursor)
    ((hf 186 (by decide)).trans h.point) (by omega) (by omega) (by omega)
  rw [evaluatePoint,semXIR_seq]
  unfold regs at hl
  refine ⟨inv_decS ht (by decide),?_,(rd_decS (by decide) _).trans hx,?_,?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · rw [rd_decS (by decide),hq,Nat.add_assoc]
  · intro j hj
    unfold Lvm.X.rdK
    rw [rd_decS (by omega)]
    by_cases eq : j = i
    · subst j
      have pt : (rd s.M 186).toNat = i := by rw [h.point,toNat_toWord (by omega)]
      rw [pt] at he
      exact hv.trans he
    · rw [hg _ (by omega) (by omega),hf _ (by omega)]
      exact h.output j (by omega)
  · intro z hz' ho
    rw [rd_decS (by omega),hg z (by omega) (by omega),hf z (by omega)]
    exact h.keep z hz' (by omega)

theorem grid_sem (p n A m : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    (hl : regs ≤ p) (hp : p+n ≤ A) (hb : A+m < 2^64) (hz : A+m ≤ s.M.size)
    (P : K[X]) (hd : P.natDegree < n) (hc : ∀ j < n, rdK s.M (p+j) = P.coeff j) :
    let t := semXIR I (grid p n A m) s
    Inv t.M ∧ (∀ j < m, rdK t.M (A+j) = P.eval (Lvm6.Subfield32.point j)) ∧
    ∀ z, 189 < z → (z < A ∨ A+m ≤ z) → rd t.M z = rd s.M z := by
  let a := semXIR I (openGrid A m) s
  have ha : Inv a.M := inv_sem I (by simp [openGrid,WF,Prim.dst]) hs
  have he : rd a.M 186 = toWord 0 ∧ rd a.M 187 = toWord A ∧ rd a.M 188 = toWord m ∧
      ∀ z, 189 < z → rd a.M z = rd s.M z := by
    unfold a openGrid
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z hz'; simp [show z ≠ 186 by omega,show z ≠ 187 by omega,show z ≠ 188 by omega]
  have h0 := grid_entry A m P s.M a ha (size_sem I (openGrid A m) s) he.1 he.2.1 he.2.2.2
  have h := loopK_run I (c := 189) (n := 188) (evaluatePoint p n) (GridState A P s.M)
    a ha (by decide) (by decide) (by decide) he.2.2.1 (by omega) h0 (grid_step p n A m P s.M I hl hp hb hz hd hc)
  exact ⟨h.inv,h.output,h.keep⟩

end Lvm6.Balanced.Basis
