import PackedRoute

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6 Lvm6.Balanced
open Lvm6.Balanced.Rows (cursor)
set_option maxRecDepth 4000
set_option maxHeartbeats 250000

-- Keep the committed root in registers outside the reader's scratch
-- area. crWA advances by 32 on each successful copy.
def savedRoot (M : Mem) := [rd M 212, rd M 213, rd M 214, rd M 215]

def loadCursor : XIR := .seq (.load cursor 197) (.blk [
  .op .add 197 197 cOne, .op .or rQ0 212 212, .op .or rQ1 213 213,
  .op .or rQ2 214 214, .op .or rQ3 215 215])

def batchStart (k : Fin 3) : XIR := .blk [
  .const crWA (toWord Samples.base), .const 197 (toWord Rows.positions),
  .const 198 (toWord (Rows.quota k))]

def batch (l : Layer) (k : Fin 3) (b slot : Nat) : XIR :=
  .seq (batchStart k) (.loopK 196 198 (toWord (Rows.quota k))
    (.seq loadCursor (l.routedRead b slot)))

theorem recall_static : WF loadCursor ∧ LoK loadCursor ∧ NoLoopT loadCursor ∧ hasOut loadCursor = false ∧
    ∀ x, x = crWA ∨ (186 ≤ x ∧ x ≠ cursor ∧ x ≠ 197) → ¬ Writes loadCursor x := by
  simp +decide [loadCursor,WF,LoK,NoLoopT,Writes,Prim.dst,crWA,rQ0,rQ1,rQ2,rQ3,cursor]
  grind

theorem batch_static (l : Layer) (k : Fin 3) (b slot t : Nat) :
    let a := l.batch k b slot
    WF a ∧ NoLoopT a ∧ hasOut a = false ∧ sizeIR a ≤ 20544 ∧
      cost a t ≤ 14 + Rows.quota k * 185215 := by
  obtain ⟨wf,nl,ho,sz,ct,nw⟩ := routed_static l b slot t
  obtain ⟨wr,_,nr,hr,fr⟩ := recall_static
  have hn := nw 196 (by decide)
  have hc := fr 196 (.inr (by decide))
  have hk : Rows.quota k < 2^64 := by have := Rows.quota_bound k; omega
  simp [batch,batchStart,WF,NoLoopT,hasOut,Writes,wf,nl,ho,wr,nr,hr,hn,hc,crWA,
    Prim.dst,regs,sizeIR,cost,blkSteps,toNat_toWord hk]
  have hs : sizeIR loadCursor = 11 := by decide
  have ht : cost loadCursor t = 11 := by simp [loadCursor,cost,blkSteps]
  refine ⟨?_,?_,?_⟩
  · decide
  · omega
  · rw [← Nat.add_assoc]
    exact Nat.add_lt_add_of_lt_of_le (by decide : 13 < 14) (Nat.mul_le_mul_left _ (by omega))

theorem recall_sem (I : Array Word) (s : St) (hs : Inv s.M) (a : Nat) (ha : a < 2^64)
    (hp : rd s.M 197 = toWord a) :
    let t := semXIR I loadCursor s
    rd t.M cursor = rd s.M a ∧ rd t.M 197 = toWord (a+1) ∧ target t = savedRoot s.M := by
  let u := semXIR I (.load cursor 197) s
  obtain ⟨hv,hf,hm⟩ := load_sem I s hs (d := cursor) (by decide) (by decide) hp ha
  have one : rd u.M cOne = 1 := hm.2 0 (by decide)
  dsimp only
  rw [loadCursor,semXIR_seq,target,kc_blk_rd (by simp [Prim.dst,rQ0,rQ1,rQ2,rQ3]) I u hm.1]
  change rd u.M cursor = _ ∧ XOp.add.eval (rd u.M 197) (rd u.M cOne) = _ ∧
    [XOp.or.eval (rd u.M 212) (rd u.M 212),XOp.or.eval (rd u.M 213) (rd u.M 213),
     XOp.or.eval (rd u.M 214) (rd u.M 214),XOp.or.eval (rd u.M 215) (rd u.M 215)] = _
  rw [one]
  unfold u
  rw [hv,hf 197 (by decide),hp,add_one_toWord,hf 212 (by decide),hf 213 (by decide),
    hf 214 (by decide),hf 215 (by decide)]
  simp only [or_self_eval,savedRoot,and_self]

variable {c : Digest} {π : Proof} {L : Log}

structure BatchInput (l : Layer) (k : Fin 3) (r : Reader c π L) (root : Digest)
    (pos : Fin (Rows.quota k) → Nat) (rows : Fin (Rows.quota k) → ByteArray) (M : Mem) : Prop where
  mem : XB.mem6B ≤ M.size
  ptr : rd M r.slot = toWord r.start
  slot : r.slot < Samples.base
  base : XB.mem6B ≤ r.base
  index : ∀ a < L.length, rd M (r.base+a) = r.index a
  sep : rd M crSep = toWord (posE4 r.start L r.cutoff)
  rootWords : savedRoot M = lanes root
  positions : ∀ j, rd M (Rows.positions+j.val) = toWord (pos j)
  reads : ∀ j, l.Reads r root (pos j) (rows j)

structure BatchState (k : Fin 3) (rows : Fin (Rows.quota k) → ByteArray)
    (M : Mem) (n : Nat) (v : St) : Prop where
  inv : Inv v.M
  size : v.M.size = M.size
  regsEq : ∀ z ∈ [crSep,212,213,214,215], rd v.M z = rd M z
  pos : rd v.M 197 = toWord (Rows.positions+n)
  dst : rd v.M crWA = toWord (Samples.start k n)
  outside : ∀ z, regs ≤ z → (z < Samples.base ∨ Samples.start k n ≤ z) → rd v.M z = rd M z
  data : ∀ j : Fin (Rows.quota k), j.val < n → ∀ i < 32,
    rd v.M (Samples.start k j.val+i) = (little (rows j) (8*i) 8).toUInt64.toBitVec

theorem batch_initial (k : Fin 3) (rows : Fin (Rows.quota k) → ByteArray)
    (I : Array Word) (s : St) (hs : Inv s.M) :
    let u := semXIR I (batchStart k) s
    rd u.M 198 = toWord (Rows.quota k) ∧
    BatchState k rows s.M 0 ⟨entryK 196 198 (toWord (Rows.quota k)) u.M,u.o⟩ := by
  let u := semXIR I (batchStart k) s
  have hw : WF (batchStart k) := by simp [batchStart,WF,Prim.dst,crWA]
  have hm : Inv u.M := inv_sem I hw hs
  have he := fun {i : Nat} => entryK_frame (i := i) (c := 196) (n := 198) (K := toWord (Rows.quota k)) u.M
  have hr : rd u.M 198 = toWord (Rows.quota k) ∧ rd u.M 197 = toWord Rows.positions ∧
      rd u.M crWA = toWord Samples.base := by
    unfold u batchStart
    rw [kc_blk_rd (by simp [Prim.dst,crWA]) I s hs.1]
    simp [kcEval,kcStep,upd,crWA]
  dsimp only
  have hsize : u.M.size = s.M.size := size_sem ..
  change rd u.M 198 = _ ∧ BatchState k rows s.M 0 ⟨entryK 196 198 (toWord (Rows.quota k)) u.M,u.o⟩
  refine And.intro ?_ ?_
  · exact hr.1
  constructor <;> dsimp only
  · exact inv_entryK (c := 196) (n := 198) (K := toWord (Rows.quota k)) hm (by decide)
  · exact (size_entryK ..).trans hsize
  · intro z hz
    refine (he (i := z) ?_ ?_).trans (frame I _ s hw hs z ?_ ?_) <;>
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz <;>
      rcases hz with rfl|rfl|rfl|rfl|rfl <;> simp +decide [batchStart,Writes,Prim.dst]
  · rw [Nat.add_zero]
    refine (he (i := 197) (by decide) (by decide)).trans ?_
    exact hr.2.1
  · refine (he (i := crWA) (by decide) (by decide)).trans ?_
    simpa [Samples.start] using hr.2.2
  · intro z hz _
    refine (he (i := z) ?_ ?_).trans (hframe I (batchStart k) s (by simp [batchStart,Lo,Prim.dst,regs,crWA]) z hz) <;>
      unfold regs at hz <;> simp [cTmp] <;> omega
  · intro j hj; exact False.elim (Nat.not_lt_zero _ hj)

variable {l : Layer} {k : Fin 3} {r : Reader c π L} {root : Digest}
  {pos : Fin (Rows.quota k) → Nat} {rows : Fin (Rows.quota k) → ByteArray} {M : Mem}

theorem batch_step (h : l.BatchInput k r root pos rows M)
    (j : Nat) (s : St) (hj : j < Rows.quota k) (v : BatchState k rows M j s) :
    BatchState k rows M (j+1) (decS 196 (semXIR (crTape c π L)
      (.seq loadCursor (l.routedRead r.base r.slot)) s)) := by
  let I := crTape c π L
  let u := semXIR I loadCursor s
  let a := l.routedRead r.base r.slot
  let t := semXIR I a u
  rw [semXIR_seq]
  change BatchState k rows M (j+1) (decS 196 t)
  obtain ⟨wf,lo,_,_,nw⟩ := recall_static
  have high := hframeK I loadCursor s lo
  have low := frame I loadCursor s wf v.inv
  have hq := Rows.quota_bound k
  obtain ⟨_,hb,hp,_,he⟩ := Samples.limits k
  have hstep : Samples.start k (j+1) = Samples.start k j + 32 := Samples.start_step k j
  have last : Samples.start k j + 32 < XB.mem6B := by
    rw [← hstep]
    exact lt_of_le_of_lt (Samples.start_mono k hj) he
  have first : Samples.base ≤ Samples.start k j := Nat.le_add_right ..
  have addr : regs ≤ Rows.positions + j ∧ Rows.positions + j < Samples.base := by
    have : regs ≤ Rows.positions := by decide
    omega
  have small : XB.mem6B + 34 < 2^64 := by decide
  have ux : u.M.size = M.size := (size_sem ..).trans v.size
  obtain ⟨cur,inc,dig⟩ := recall_sem I s v.inv (Rows.positions+j) (by omega) v.pos
  have hu : Primed r root (pos ⟨j,hj⟩) u := by
    refine ⟨inv_sem I wf v.inv,?_,?_,?_,?_,?_⟩
    · exact (high _ r.hs).trans ((v.outside _ r.hs (.inl h.slot)).trans h.ptr)
    · exact (low crSep (by decide) (nw _ (.inr (by decide)))).trans
        ((v.regsEq crSep (by simp)).trans h.sep)
    · intro i hi
      have hbi := r.hb.trans (Nat.le_add_right r.base i)
      exact (high _ hbi).trans ((v.outside _ hbi (.inr (by have := h.base; omega))).trans (h.index i hi))
    · exact cur.trans ((v.outside _ addr.1 (.inl addr.2)).trans (h.positions ⟨j,hj⟩))
    · refine dig.trans (Eq.trans ?_ h.rootWords)
      simp only [savedRoot,v.regsEq 212 (by simp),v.regsEq 213 (by simp),
        v.regsEq 214 (by simp),v.regsEq 215 (by simp)]
  obtain ⟨ht,hd,words,fr⟩ := l.routed_sem r _ root _ (h.reads ⟨j,hj⟩) u hu
    (Samples.start k j) (hb.trans first) (by omega) (by have := h.mem; omega)
    ((low crWA (by decide) (nw _ (.inl rfl))).trans v.dst)
  obtain ⟨wa,_,_,_,_,fa⟩ := l.routed_static r.base r.slot 0
  have keep (z : Nat) (hz : 186 ≤ z) (hz' : z < regs) (hne : 196 ≠ z) :
      rd (decS 196 t).M z = rd u.M z :=
    (rd_decS hne t).trans (frame I a u wa hu.inv z hz' (fa z hz))
  have outside (z : Nat) (hz : regs ≤ z) (ho : z < Samples.start k j ∨ Samples.start k j + 32 ≤ z) :
      rd (decS 196 t).M z = rd s.M z :=
    (rd_decS (by unfold regs at hz; omega : 196 ≠ z) t).trans ((fr z hz ho).trans (high z hz))
  constructor
  · exact inv_decS (s := t) ht (by decide)
  · simp only [size_decS,t,size_sem,ux]
  · intro z hz
    refine (keep z ?_ ?_ ?_).trans ((low z ?_ (nw z (.inr ?_))).trans (v.regsEq z hz)) <;>
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz <;>
      rcases hz with rfl|rfl|rfl|rfl|rfl <;> decide
  · rw [← Nat.add_assoc]
    exact (keep 197 (by decide) (by decide) (by decide)).trans inc
  · rw [hstep]
    exact (rd_decS (by decide : 196 ≠ crWA) t).trans hd
  · intro z hz ho
    exact (outside z hz (by omega)).trans (v.outside _ hz (by omega))
  · intro i hi n hn
    by_cases eq : i.val = j
    · have eq' : i = ⟨j,hj⟩ := Fin.ext eq
      subst i
      exact (rd_decS (i := Samples.start k j+n) (c := 196)
        (by unfold regs at hb; omega) t).trans (words n hn)
    · have hi' : i.val < j := by omega
      have hi'' := Samples.start_mono k (show i.val+1 ≤ j from hi')
      rw [Samples.start_step,Samples.width] at hi''
      have : Samples.base ≤ Samples.start k i.val := Nat.le_add_right ..
      exact (outside (Samples.start k i.val+n) ((hb.trans this).trans (Nat.le_add_right ..))
        (.inl (lt_of_lt_of_le (Nat.add_lt_add_left hn _) hi''))).trans (v.data i hi' n hn)

theorem batch_sem (h : l.BatchInput k r root pos rows M) (s : St) (hs : Inv s.M) (hm : s.M = M) :
    BatchState k rows M (Rows.quota k)
      (semXIR (crTape c π L) (l.batch k r.base r.slot) s) := by
  subst M
  let I := crTape c π L
  obtain ⟨hn,h0⟩ := batch_initial k rows I s hs
  rw [batch,semXIR_seq]
  exact loopK_run I _ (BatchState k rows s.M) _ (inv_sem I (by simp [batchStart,WF,Prim.dst,crWA]) hs)
    (by decide) (by decide) (by decide) hn (by have := Rows.quota_bound k; omega) h0 (batch_step h)

open Lvm LeanVM.Parameters Polynomial Finset LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674.Recovery

-- Keep the separator, challenge, domain and sorted index regions live across decoding.
def Persistent (z : Nat) : Prop :=
  regs ≤ z ∧ (z < Rows.countAddr ∨ Rows.positions+65554 ≤ z) ∧
    (z < Samples.base ∨ XB.mem6B ≤ z)

def Retains (M N : Mem) : Prop := ∀ z, Persistent z → rd N z = rd M z

theorem batch_decode (h : l.BatchInput k r root pos rows M)
    (s : St) (hs : Inv s.M) (hm : s.M = M)
    (dom : Fin (Rows.quota k) ↪ K) (hx : ∀ i, dom i = rdK M (Rows.coords + i.val))
    (P : Fin 16 → E2[X]) (ht : DegLE (Recovery.degree k) P)
    (miss : (univ \ agree (extension dom) P (values rows)).card ≤ 4) :
    let t := semXIR (crTape c π L) (.seq (l.batch k r.base r.slot) (Decoder.columns k)) s
    Inv t.M ∧ Retains s.M t.M ∧ ∀ n < 32, ∀ j ≤ Recovery.degree k,
      rdK t.M (Decoder.destination k n+j) = Samples.project k n ((P (Recovery.slot n)).coeff j) := by
  let I := crTape c π L
  let v := semXIR I (l.batch k r.base r.slot) s
  have b := batch_sem h s hs hm
  have coords (i : Fin (Rows.quota k)) : dom i = rdK v.M (Rows.coords+i.val) := by
    refine (hx i).trans (congrArg wK (b.outside _ ?_ (.inl ?_)).symm)
    · exact le_trans (by decide : regs ≤ Rows.coords) (Nat.le_add_right ..)
    · have hq := Rows.quota_bound k
      have hh : Rows.coords + 65554 ≤ Samples.base := by decide
      omega
  have hz : XB.mem6B ≤ v.M.size := h.mem.trans_eq b.size.symm
  obtain ⟨hv,hy,keep⟩ := coefficients k I v b.inv hz dom rows coords
    (fun n hn i => b.data i i.isLt n hn) P ht miss
  rw [semXIR_seq]
  refine ⟨hv,?_,hy⟩
  intro z hz
  have sm : Samples.start k (Rows.quota k) ≤ XB.mem6B := by fin_cases k <;> decide
  have hi : Decoder.destination k 32 ≤ XB.mem6B := by fin_cases k <;> decide
  have lo : Samples.base ≤ Decoder.bank false := by decide
  obtain ⟨reg,_,addr⟩ := hz
  have h202 : 202 < regs := by decide
  exact (keep z ⟨by omega,by omega⟩).trans ((b.outside z reg (by omega)).trans (congrArg (fun m => X.rd m z) hm.symm))

end Packed674.Layer
