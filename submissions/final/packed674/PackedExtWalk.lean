import PackedExtPasses

-- Adapted from #901 CombinedCert by ext_transform.py.
namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

/-- Local interface for a merge on two adjacent source halves. -/
structure BlockOk (v : Nat) (x : XIR) : Prop where
  wf : WF x
  loop : NoLoopT x
  silent : hasOut x = false
  writes : ∀ z, 193 < z → ¬ Writes x z
  run : ∀ (I : Array Word) (s : St), Inv s.M → XB.mem6B ≤ s.M.size →
    ∀ (p q : Nat), rd s.M 195 = toWord p → rd s.M 196 = toWord q →
    regs ≤ p → regs ≤ q → p+2*2^(v+1) ≤ XB.mem6B → q+2*2^(v+1) ≤ XB.mem6B →
    (p+2*2^(v+1) ≤ q ∨ q+2*2^(v+1) ≤ p) →
    ∀ (lo hi : Nat → E2), (∀ i < 2^v, rdE2 s.M (p+2*i) = lo i) →
    (∀ i < 2^v, rdE2 s.M (p+2*2^v+2*i) = hi i) →
    (∀ i < 2*2^(v+1), rd s.M (q+i) = 0) →
    let t := semXIR I x s
    Inv t.M ∧ (∀ i < 2^(v+1), rdE2 t.M (q+2*i) = merge v lo hi i) ∧
    ∀ z, 193 < z → (z < q ∨ q+2*2^(v+1) ≤ z) → rd t.M z = rd s.M z

def stageStart (src dst h v : Nat) : XIR := .blk [
  .const 195 (toWord src),.const 196 (toWord dst),.const 197 (toWord (2^(h-(v+1))))]
def stageAdvance (v : Nat) : XIR := .blk [
  .const 194 (toWord (2*2^(v+1))),.op .add 195 195 194,.op .add 196 196 194]
def stageWalk (src dst h v : Nat) (x : XIR) : XIR :=
  .seq (stageStart src dst h v)
    (.loopK 198 197 (toWord (2^(h-(v+1)))) (.seq x (stageAdvance v)))

theorem stage_count (h v : Nat) (hh : h ≤ 17) : 2^(h-(v+1)) < (2:Nat)^64 :=
  Nat.pow_lt_pow_right (by decide) (by omega)

theorem stageWalk_static (src dst h v : Nat) (x : XIR) (ok : BlockOk v x) (hh : h ≤ 17) :
    WF (stageWalk src dst h v x) ∧ NoLoopT (stageWalk src dst h v x) ∧
    hasOut (stageWalk src dst h v x) = false ∧
    sizeIR (stageWalk src dst h v x) = 23+sizeIR x ∧
    (∀ t, cost (stageWalk src dst h v x) t = 14+2^(h-(v+1))*(cost x t+9)) ∧
    ∀ z, 198 < z → ¬ Writes (stageWalk src dst h v x) z := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [stageWalk,stageStart,stageAdvance,WF,Prim.dst,ok.wf,Writes,
      ok.writes 198 (by decide),cTmp,regs]
  · simp [stageWalk,stageStart,stageAdvance,NoLoopT,ok.loop]
  · simp [stageWalk,stageStart,stageAdvance,hasOut,ok.silent]
  · simp [stageWalk,stageStart,stageAdvance,sizeIR,blkSteps]; omega
  · intro t
    simp [stageWalk,stageStart,stageAdvance,cost,blkSteps,toNat_toWord (stage_count h v hh)]
    ring
  · intro z hz
    simp [stageWalk,stageStart,stageAdvance,Writes,Prim.dst,ok.writes z (by omega),cTmp]; omega

structure StageWalkInv (M : Mem) (src dst v : Nat) (a : Nat → E2) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  read : rd s.M 195 = toWord (src+j*(2*2^(v+1)))
  write : rd s.M 196 = toWord (dst+j*(2*2^(v+1)))
  out : ∀ b < j, ∀ i < 2^(v+1),
    rdE2 s.M (dst+b*(2*2^(v+1))+2*i) = forward (v+1) (fun u => a (b*2^(v+1)+u)) i
  keep : ∀ z, 198 < z → (z < dst ∨ dst+j*(2*2^(v+1)) ≤ z) → rd s.M z = rd M z

theorem stageAdvance_sem (v : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    {p q : Nat} (hp : rd s.M 195 = toWord p) (hq : rd s.M 196 = toWord q) :
    let t := semXIR I (stageAdvance v) s
    Inv t.M ∧ rd t.M 195 = toWord (p+2*2^(v+1)) ∧ rd t.M 196 = toWord (q+2*2^(v+1)) ∧
    ∀ z, 196 < z → rd t.M z = rd s.M z := by
  refine ⟨inv_sem I (by simp [stageAdvance,WF,Prim.dst]) hs,?_⟩
  rw [stageAdvance,kc_blk_rd (by simp [Prim.dst]) I s hs.1]
  simp [kcEval,kcStep,upd,hp,hq,add_toWord]
  intro z hz
  simp [show z ≠ 194 by omega,show z ≠ 195 by omega,show z ≠ 196 by omega]

theorem stageWalk_entry (src dst h v : Nat) (a : Nat → E2) (M : Mem) (s : St)
    (hs : Inv s.M) (hz : s.M.size = M.size)
    (hp : rd s.M 195 = toWord src) (hq : rd s.M 196 = toWord dst)
    (hf : ∀ z, 198 < z → rd s.M z = rd M z) :
    StageWalkInv M src dst v a 0 ⟨entryK 198 197 (toWord (2^(h-(v+1)))) s.M,s.o⟩ := by
  refine ⟨inv_entryK hs (by decide),?_,?_,?_,fun _ hb => False.elim (by omega),?_⟩
  · simp only [size_entryK,hz]
  · rw [entryK_frame _ (by decide) (by decide),zero_mul,Nat.add_zero,hp]
  · rw [entryK_frame _ (by decide) (by decide),zero_mul,Nat.add_zero,hq]
  · intro z he _
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega),hf z he]

theorem stageWalk_start (src dst h v : Nat) (a : Nat → E2) (I : Array Word) (s : St)
    (hs : Inv s.M) :
    let t := semXIR I (stageStart src dst h v) s
    Inv t.M ∧ rd t.M 197 = toWord (2^(h-(v+1))) ∧
    StageWalkInv s.M src dst v a 0 ⟨entryK 198 197 (toWord (2^(h-(v+1)))) t.M,t.o⟩ := by
  let t := semXIR I (stageStart src dst h v) s
  have ht : Inv t.M := inv_sem I (by simp [stageStart,WF,Prim.dst]) hs
  have he : rd t.M 195 = toWord src ∧ rd t.M 196 = toWord dst ∧
      rd t.M 197 = toWord (2^(h-(v+1))) ∧ ∀ z, 198 < z → rd t.M z = rd s.M z := by
    unfold t stageStart
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z hz
    simp [show z ≠ 195 by omega,show z ≠ 196 by omega,show z ≠ 197 by omega]
  exact ⟨ht,he.2.2.1,stageWalk_entry src dst h v a s.M t ht (size_sem I _ s) he.1 he.2.1 he.2.2.2⟩

theorem stageWalk_block (src dst h v : Nat) (x : XIR) (ok : BlockOk v x) (hv : v < h)
    (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (ls : regs ≤ src) (ld : regs ≤ dst)
    (bs : src+2*2^h ≤ XB.mem6B) (bd : dst+2*2^h ≤ XB.mem6B)
    (sep : src+2*2^h ≤ dst ∨ dst+2*2^h ≤ src)
    (a : Nat → E2) (ha : Layer M src h v a) (zero : ∀ i < 2*2^h, rd M (dst+i) = 0)
    (j : Nat) (s : St) (hj : j < 2^(h-(v+1))) (hs : StageWalkInv M src dst v a j s) :
    let q := dst+j*(2*2^(v+1))
    let t := semXIR I x s
    Inv t.M ∧ (∀ i < 2^(v+1), rdE2 t.M (q+2*i) = forward (v+1) (fun u => a (j*2^(v+1)+u)) i) ∧
    ∀ z, 193 < z → (z < q ∨ q+2*2^(v+1) ≤ z) → rd t.M z = rd s.M z := by
  have bound := Layer.block_bound hv j hj
  let p := src+j*(2*2^(v+1))
  let q := dst+j*(2*2^(v+1))
  have read (k : Nat) (hk : k < 2*2^(v+1)) :
      rd s.M (p+k) = rd M (p+k) := by
    unfold regs at ls
    unfold p
    exact hs.keep _ (by omega) (by omega)
  have he (k : Nat) (hk : k+1 < 2*2^(v+1)) :
      rdE2 s.M (p+k) = rdE2 M (p+k) := by
    apply rdE2_of_frame (read k (by omega))
    rw [Nat.add_assoc]; exact read (k+1) hk
  have clear (k : Nat) (hk : k < 2*2^(v+1)) : rd s.M (q+k) = 0 := by
    unfold regs at ld
    unfold q
    rw [hs.keep _ (by omega) (by omega),Nat.add_assoc]
    exact zero _ (by omega)
  obtain ⟨hl,hr⟩ := ha.pair hv j hj
  have hp : p = src+2*(j*2^(v+1)) := by unfold p; rw [Nat.mul_left_comm j]
  have hw : 2^(v+1) = 2^v*2 := pow_succ _ _
  have hs' : XB.mem6B ≤ s.M.size := hz.trans_eq hs.size.symm
  have low (i : Nat) (hi : i < 2^v) :
      rdE2 s.M (p+2*i) = forward v (fun u => a (j*2^(v+1)+u)) i := by
    rw [he _ (by omega),hp]; exact hl i hi
  have high (i : Nat) (hi : i < 2^v) :
      rdE2 s.M (p+2*2^v+2*i) = forward v (fun u => a (j*2^(v+1)+(2^v+u))) i := by
    rw [Nat.add_assoc,he _ (by omega),hp,← Nat.add_assoc]; exact hr i hi
  obtain ⟨ht,out,keep⟩ := ok.run I s hs.inv hs' p q hs.read hs.write
    (by unfold p; omega) (by unfold q; omega) (by unfold p; omega) (by unfold q; omega)
    (by unfold p q; omega) _ _ low high clear
  refine ⟨ht,fun i hi => ?_,keep⟩
  rw [forward]
  exact out i hi

theorem stageWalk_step (src dst h v : Nat) (x : XIR) (ok : BlockOk v x) (hv : v < h)
    (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (ls : regs ≤ src) (ld : regs ≤ dst)
    (bs : src+2*2^h ≤ XB.mem6B) (bd : dst+2*2^h ≤ XB.mem6B)
    (sep : src+2*2^h ≤ dst ∨ dst+2*2^h ≤ src)
    (a : Nat → E2) (ha : Layer M src h v a) (zero : ∀ i < 2*2^h, rd M (dst+i) = 0)
    (j : Nat) (s : St) (hj : j < 2^(h-(v+1))) (hs : StageWalkInv M src dst v a j s) :
    StageWalkInv M src dst v a (j+1) (decS 198 (semXIR I (.seq x (stageAdvance v)) s)) := by
  let t := semXIR I x s
  obtain ⟨ht,out,keep⟩ := stageWalk_block src dst h v x ok hv I M hz ls ld bs bd sep a ha zero j s hj hs
  unfold regs at ld
  have hp := (keep 195 (by decide) (by omega)).trans hs.read
  have hq := (keep 196 (by decide) (by omega)).trans hs.write
  obtain ⟨hu,hr,hw,hf⟩ := stageAdvance_sem v I t ht hp hq
  let w := decS 198 (semXIR I (stageAdvance v) t)
  have same (z : Nat) (he : 198 < z) : rd w.M z = rd t.M z :=
    (rd_decS (by omega) _).trans (hf _ (by omega))
  rw [semXIR_seq]
  refine ⟨inv_decS hu (by decide),?_,?_,?_,?_,?_⟩
  · simp only [size_decS,size_sem,hs.size]
  · rw [rd_decS (by decide),hr,Nat.succ_mul j,Nat.add_assoc]
  · rw [rd_decS (by decide),hw,Nat.succ_mul j,Nat.add_assoc]
  · intro b hb i hi
    have hu' := rdE2_of_frame (same (dst+b*(2*2^(v+1))+2*i) (by omega))
      (same _ (by omega))
    refine hu'.trans ?_
    by_cases he : b = j
    · subst b; exact out i hi
    · have hbj : b < j := by omega
      have bound := Nat.mul_le_mul_right (2*2^(v+1)) (Nat.succ_le_of_lt hbj)
      rw [Nat.succ_mul] at bound
      exact (rdE2_of_frame (keep _ (by omega) (by omega)) (keep _ (by omega) (by omega))).trans
        (hs.out b hbj i hi)
  · intro z he ho
    rw [Nat.succ_mul] at ho
    exact (same z he).trans ((keep z (by omega) (by omega)).trans (hs.keep z he (by omega)))

theorem stageWalk_sem (src dst h v : Nat) (x : XIR) (ok : BlockOk v x) (hh : h ≤ 17)
    (hv : v < h) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (ls : regs ≤ src) (ld : regs ≤ dst)
    (bs : src+2*2^h ≤ XB.mem6B) (bd : dst+2*2^h ≤ XB.mem6B)
    (sep : src+2*2^h ≤ dst ∨ dst+2*2^h ≤ src)
    (a : Nat → E2) (ha : Layer s.M src h v a) (zero : ∀ i < 2*2^h, rd s.M (dst+i) = 0) :
    let t := semXIR I (stageWalk src dst h v x) s
    Inv t.M ∧ Layer t.M dst h (v+1) a ∧
    ∀ z, 198 < z → (z < dst ∨ dst+2*2^h ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨hu,hn,h0⟩ := stageWalk_start src dst h v a I s hs
  have he := loopK_run I (c := 198) (n := 197) (.seq x (stageAdvance v))
    (StageWalkInv s.M src dst v a) _ hu (by decide) (by decide) (by decide) hn
    (stage_count h v hh) h0 (stageWalk_step src dst h v x ok hv I s.M hz ls ld bs bd sep a ha zero)
  refine ⟨he.inv,?_,?_⟩
  · intro b hb i hi
    rw [mul_add,← Nat.add_assoc,Nat.mul_left_comm 2 b]
    exact he.out b hb i hi
  · intro z he' ho
    exact he.keep z he' (by rw [Layer.total hv]; exact ho)

end Lvm6.Balanced.Basis
