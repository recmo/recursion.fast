import PackedExtReverse

-- Adapted from #901 CombinedCert by ext_transform.py.
namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters BinaryField
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Both reads precede the write, so this also works when the pointers coincide. -/
def shiftOps (w : K) : List SOp := [
  .ld 88 190,.ld 89 191,.cst 90 (BF64.toBitVec w),.mul 88 88 90,.op .xor 89 89 88]

def shiftCell (w : K) : XIR := .seq (sIR (shiftOps w))
  (.seq (.store 191 89) (.seq (Samples.inc 190) (Samples.inc 191)))

theorem shiftOps_ok (w : K) : ∀ o ∈ shiftOps w, o.Ok := by
  simp [shiftOps,SOp.Ok,Trk,regs]

theorem shiftOps_frame (w : K) (z : Nat) (hz : 90 < z) : ¬ Writes (sIR (shiftOps w)) z := by
  simp [writes_sIR_iff,shiftOps,SOp.Wr,SOp.dst,SOp.isMul]; omega

theorem shiftCell_static (w : K) :
    WF (shiftCell w) ∧ NoLoopT (shiftCell w) ∧ hasOut (shiftCell w) = false ∧
    sizeIR (shiftCell w) = 33 ∧ (∀ t, cost (shiftCell w) t = 32) ∧
    ∀ z, 191 < z → ¬ Writes (shiftCell w) z := by
  refine ⟨⟨wf_sIR _ (shiftOps_ok w),by simp [Samples.inc,WF,Prim.dst,cTmp]⟩,
    ⟨noLoopT_sIR _,by simp [Samples.inc,NoLoopT]⟩,?_,?_,?_,?_⟩
  · simp [shiftCell,Samples.inc,hasOut,hasOut_sIR]
  · simp [shiftCell,Samples.inc,sizeIR,sizeIR_sIR,shiftOps,sSize,blkSteps]
  · intro t; simp [shiftCell,Samples.inc,cost,cost_sIR,shiftOps,sCost,blkSteps]
  · intro z hz
    simp [shiftCell,Samples.inc,Writes,Prim.dst,cTmp,shiftOps_frame w z (by omega)]; omega

theorem shiftOps_sem (w : K) (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat}
    (hp : rd s.M 190 = toWord p) (hq : rd s.M 191 = toWord q)
    (hl : regs ≤ p) (hr : regs ≤ q) (bp : p < 2^64) (bq : q < 2^64) :
    let t := semXIR I (sIR (shiftOps w)) s
    Inv t.M ∧ rdK t.M 89 = rdK s.M q + rdK s.M p * w ∧
    ∀ z, 90 < z → rd t.M z = rd s.M z := by
  have load : sLd (rd s.M) (shiftOps w) (rd s.M) := by
    simp [shiftOps,sLd,SOp.LdOk,SOp.step,hp,hq,toNat_toWord bp,toNat_toWord bq,hl,hr]
  obtain ⟨he,hf,hi,_⟩ := sIR_sem I _ _ s _ hs (shiftOps_ok w)
    (fun _ _ => rfl) (fun _ _ => rfl) load
  refine ⟨hi,?_,?_⟩
  · have enc : wK (BF64.toBitVec w) = w := by
      apply BF64.toBitVec_injective
      rw [wK,BF64.toBitVec_ofBitVec]
    unfold Lvm.X.rdK
    rw [he 89 (by simp [Trk,regs])]
    simp [shiftOps,sRun,SOp.step,hp,hq,toNat_toWord bp,toNat_toWord bq,
      eval_xor,wK_xor,mulKW_spec,enc]
  · intro z hz
    by_cases h : z < regs
    · exact frame I _ s (wf_sIR _ (shiftOps_ok w)) hs z h (shiftOps_frame w z hz)
    · exact hf z (by omega)

theorem shiftCell_sem (w : K) (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat}
    (hp : rd s.M 190 = toWord p) (hq : rd s.M 191 = toWord q)
    (hl : regs ≤ p) (hr : regs ≤ q) (bp : p < 2^64) (bq : q < 2^64) (hz : q < s.M.size) :
    let t := semXIR I (shiftCell w) s
    Inv t.M ∧ rd t.M 190 = toWord (p+1) ∧ rd t.M 191 = toWord (q+1) ∧
    rdK t.M q = rdK s.M q + rdK s.M p * w ∧
    ∀ z, 191 < z → z ≠ q → rd t.M z = rd s.M z := by
  let a := semXIR I (sIR (shiftOps w)) s
  let b := semXIR I (.store 191 89) a
  let c := semXIR I (Samples.inc 190) b
  obtain ⟨ia,ea,fa⟩ := shiftOps_sem w I s hs hp hq hl hr bp bq
  have ptr : rd a.M 191 = toWord q := (fa 191 (by decide)).trans hq
  have size : q < a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨eb,fb,ib⟩ := store_sem I a ia (v := 89) (by decide) (by decide) ptr hr bq size
  unfold regs at hr
  have src : rd b.M 190 = toWord p :=
    (fb 190 (by omega) (by decide)).trans ((fa 190 (by decide)).trans hp)
  obtain ⟨ic,ec,fc⟩ := Samples.inc_sem I b ib (by decide) (by decide) src
  have dst : rd c.M 191 = toWord q :=
    (fc 191 (by decide)).trans ((fb 191 (by omega) (by decide)).trans ptr)
  obtain ⟨it,et,ft⟩ := Samples.inc_sem I c ic (by decide) (by decide) dst
  dsimp only [shiftCell,semXIR_seq]
  refine ⟨it,(ft 190 (by decide)).trans ec,et,?_,?_⟩
  · exact (congrArg wK ((ft q (by omega)).trans ((fc q (by omega)).trans eb))).trans ea
  · intro z h1 h2
    exact (ft z (by omega)).trans ((fc z (by omega)).trans
      ((fb z h2 (by unfold cTmp; omega)).trans (fa z (by omega))))

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters BinaryField
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

def shiftStart (a b n : Nat) : XIR := .blk [
  .const 190 (toWord a),.op .add 190 195 190,.const 191 (toWord b),.op .add 191 196 191,
  .const 192 (toWord n)]

def shiftRun (a b n : Nat) (w : K) : XIR :=
  .seq (shiftStart a b n) (.loopK 193 192 (toWord n) (shiftCell w))

theorem shiftRun_static (a b n : Nat) (w : K) (hn : n < 2^64) :
    WF (shiftRun a b n w) ∧ NoLoopT (shiftRun a b n w) ∧ hasOut (shiftRun a b n w) = false ∧
    sizeIR (shiftRun a b n w) = 54 ∧ (∀ t, cost (shiftRun a b n w) t = 18+35*n) ∧
    ∀ z, 193 < z → ¬ Writes (shiftRun a b n w) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := shiftCell_static w
  simp [shiftRun,shiftStart,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,Writes,cTmp,regs,
    hw,hl,ho,hz,hc,toNat_toWord hn,hf 193 (by decide)]
  constructor
  · omega
  · intro z he; exact ⟨by omega,by omega,by omega,hf z (by omega)⟩

structure Shifting (M : Mem) (p q : Nat) (w : K) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  src : rd s.M 190 = toWord (p+j)
  dst : rd s.M 191 = toWord (q+j)
  out : ∀ i < j, rdK s.M (q+i) = rdK M (q+i) + rdK M (p+i)*w
  keep : ∀ z, 193 < z → (z < q ∨ q+j ≤ z) → rd s.M z = rd M z

theorem shift_begin (M : Mem) (t : St) (ht : Inv t.M) (hz : t.M.size = M.size)
    (n p q : Nat) (w : K) (hp : rd t.M 190 = toWord p) (hq : rd t.M 191 = toWord q)
    (hf : ∀ z, 193 < z → rd t.M z = rd M z) :
    Shifting M p q w 0 ⟨entryK 193 192 (toWord n) t.M,t.o⟩ := by
  refine ⟨inv_entryK ht (by decide),?_,?_,?_,fun _ hi => False.elim (by omega),?_⟩
  · simp only [size_entryK,hz]
  · rw [entryK_frame _ (by decide) (by decide)]; exact hp
  · rw [entryK_frame _ (by decide) (by decide)]; exact hq
  · intro z h _
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact hf z h

theorem shift_entry (a b n p q : Nat) (w : K) (I : Array Word) (s : St) (hs : Inv s.M)
    (hp : rd s.M 195 = toWord p) (hq : rd s.M 196 = toWord q) :
    let t := semXIR I (shiftStart a b n) s
    Inv t.M ∧ rd t.M 192 = toWord n ∧
    Shifting s.M (p+a) (q+b) w 0 ⟨entryK 193 192 (toWord n) t.M,t.o⟩ := by
  let t := semXIR I (shiftStart a b n) s
  have ht : Inv t.M := inv_sem I (by simp [shiftStart,WF,Prim.dst]) hs
  have he : rd t.M 190 = toWord (p+a) ∧ rd t.M 191 = toWord (q+b) ∧ rd t.M 192 = toWord n ∧
      ∀ z, 193 < z → rd t.M z = rd s.M z := by
    unfold t shiftStart
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd,hp,hq,add_toWord]
    intro z h; simp [show z ≠ 190 by omega,show z ≠ 191 by omega,show z ≠ 192 by omega]
  exact ⟨ht,he.2.2.1,shift_begin s.M t ht (size_sem ..) n _ _ w he.1 he.2.1 he.2.2.2⟩

structure Windows (p q n : Nat) : Prop where
  src : regs ≤ p
  dst : regs ≤ q
  upper : p+n ≤ XB.mem6B
  bound : q+n ≤ XB.mem6B
  apart : p+n ≤ q ∨ q+n ≤ p

theorem shift_step (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    {p q n : Nat} (win : Windows p q n) (w : K)
    (j : Nat) (s : St) (hj : j < n) (h : Shifting M p q w j s) :
    Shifting M p q w (j+1) (decS 193 (semXIR I (shiftCell w) s)) := by
  obtain ⟨hl,hr,bp,bq,sep⟩ := win
  have hh : XB.mem6B < 2^64 := by decide
  have size := h.size
  obtain ⟨ht,sp,sq,eq,hf⟩ := shiftCell_sem w I s h.inv h.src h.dst
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have rg : 193 < regs := by decide
  refine ⟨inv_decS ht (by decide),?_,?_,?_,?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · rw [rd_decS (by decide),sp,Nat.add_assoc]
  · rw [rd_decS (by decide),sq,Nat.add_assoc]
  · intro i hi
    unfold Lvm.X.rdK
    rw [rd_decS (by omega)]
    by_cases e : i = j
    · subst i
      exact eq.trans (by unfold Lvm.X.rdK; rw [h.keep (q+j) (by omega) (.inr le_rfl),
        h.keep (p+j) (by omega) (by omega)])
    · rw [hf _ (by omega) (by omega)]
      exact h.out i (by omega)
  · intro z hr ho
    rw [rd_decS (by omega),hf _ (by omega) (by omega),h.keep _ hr (by omega)]

theorem shiftRun_sem (a b n : Nat) (w : K) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) {p q : Nat}
    (hp : rd s.M 195 = toWord p) (hq : rd s.M 196 = toWord q) (win : Windows (p+a) (q+b) n) :
    Shifting s.M (p+a) (q+b) w n (semXIR I (shiftRun a b n w) s) := by
  obtain ⟨ht,hn,h0⟩ := shift_entry a b n p q w I s hs hp hq
  have hb : n < 2^64 := by
    have := win.upper
    have : XB.mem6B < 2^64 := by decide
    omega
  exact loopK_run I (c := 193) (n := 192) (shiftCell w) (Shifting s.M (p+a) (q+b) w)
    _ ht (by decide) (by decide) (by decide) hn hb h0 (shift_step I s.M hz win w)

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- After n passes, the output contains the low block plus the first
n shifted and scaled copies of the high block. -/
noncomputable def mergePrefix (v : Nat) (lo hi : Nat → E2) (n t : Nat) : E2 :=
  (if t < 2^v then lo t else 0) +
    ∑ d ∈ Finset.range n, if 2^d ≤ t ∧ t-2^d < 2^v then
      hi (t-2^d) * algebraMap K E2 (factor v d) else 0

theorem mergePrefix_zero (v : Nat) (lo hi : Nat → E2) (t : Nat) :
    mergePrefix v lo hi 0 t = if t < 2^v then lo t else 0 := by
  simp [mergePrefix]

theorem mergePrefix_finish (v : Nat) (lo hi : Nat → E2) (t : Nat) :
    mergePrefix v lo hi (v+1) t = merge v lo hi t := rfl

theorem mergePrefix_step (v : Nat) (lo hi : Nat → E2) (n t : Nat) :
    mergePrefix v lo hi (n+1) t = mergePrefix v lo hi n t +
      if 2^n ≤ t ∧ t-2^n < 2^v then hi (t-2^n) * algebraMap K E2 (factor v n) else 0 := by
  rw [mergePrefix,Finset.sum_range_succ,← add_assoc,mergePrefix]

def MergeState (M : Mem) (dst v : Nat) (lo hi : Nat → E2) (n : Nat) : Prop :=
  ∀ t < 2^(v+1), rdE2 M (dst+2*t) = mergePrefix v lo hi n t

/-- The machine updates both base-field limbs using the same scalar.
The frame need only cover the remaining words in the destination block. -/
def Shifted (M N : Mem) (src dst v n : Nat) : Prop :=
  (∀ i < 2*2^v, rdK N (dst+2*2^n+i) =
    rdK M (dst+2*2^n+i) + rdK M (src+2*2^v+i)*factor v n) ∧
  ∀ z, dst ≤ z → z < dst+2*2^(v+1) → (z < dst+2*2^n ∨ dst+2*2^n+2*2^v ≤ z) →
    rd N z = rd M z

variable {M N : Mem} {src dst v n : Nat} {lo hi : Nat → E2}

theorem MergeState.zero (h : ∀ t < 2^(v+1),
    rdE2 M (dst+2*t) = if t < 2^v then lo t else 0) :
    MergeState M dst v lo hi 0 := by
  intro t ht
  rw [mergePrefix_zero,h t ht]

theorem MergeState.finish (h : MergeState M dst v lo hi (v+1)) :
    ∀ t < 2^(v+1), rdE2 M (dst+2*t) = merge v lo hi t := by
  intro t ht
  rw [h t ht,mergePrefix_finish]

theorem Shifted.at_offset (ha : Shifted M N src dst v n) (i : Nat) (hi' : i < 2^v) :
    rdE2 N (dst+2*2^n+2*i) = rdE2 M (dst+2*2^n+2*i) +
      rdE2 M (src+2*2^v+2*i) * algebraMap K E2 (factor v n) := by
  have hr := ha.1 (2*i) (by omega)
  have he := ha.1 (2*i+1) (by omega)
  rw [← Nat.add_assoc,← Nat.add_assoc] at he
  apply QuadraticAlgebra.ext <;> simp [Lvm6.X.rdE2,hr,he]

theorem MergeState.step (h : MergeState M dst v lo hi n)
    (hs : ∀ i < 2^v, rdE2 M (src+2*2^v+2*i) = hi i)
    (ha : Shifted M N src dst v n) :
    MergeState N dst v lo hi (n+1) := by
  intro t ht
  rw [mergePrefix_step,← h t ht]
  split
  next hin =>
    have he := ha.at_offset (t-2^n) hin.2
    rw [hs _ hin.2,show dst+2*2^n+2*(t-2^n) = dst+2*t by omega] at he
    exact he
  next hout =>
    rw [add_zero]
    exact rdE2_of_frame (ha.2 _ (by omega) (by omega) (by omega))
      (ha.2 _ (by omega) (by omega) (by omega))

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- After v merge stages each contiguous block is the monomial expansion
of the corresponding block of the original normalized coefficient vector. -/
def Layer (M : Mem) (src h v : Nat) (a : Nat → E2) : Prop :=
  ∀ b < 2^(h-v), ∀ i < 2^v,
    rdE2 M (src+2*(b*2^v+i)) = forward v (fun j => a (b*2^v+j)) i

variable {M : Mem} {src h v : Nat} {a : Nat → E2}

theorem Layer.zero (read : ∀ i < 2^h, rdE2 M (src+2*i) = a i) :
    Layer M src h 0 a := by
  intro b hb i hi
  have he : i = 0 := by simpa using hi
  subst i
  simpa [forward] using read b hb

theorem Layer.finish (layer : Layer M src h h a) :
    ∀ i < 2^h, rdE2 M (src+2*i) = forward h a i := by
  intro i hi
  simpa using layer 0 (by simp) i hi

theorem Layer.total (hv : v < h) :
    2^(h-(v+1))*(2*2^(v+1)) = 2*2^h := by
  rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hv]

theorem Layer.block_bound (hv : v < h) (b : Nat) (hb : b < 2^(h-(v+1))) :
    b*(2*2^(v+1))+2*2^(v+1) ≤ 2*2^h := by
  rw [← Nat.succ_mul,← Layer.total hv]
  exact Nat.mul_le_mul_right _ hb

/-- Consecutive source blocks 2b and 2b+1 share one destination
window. The two right sides are exactly the inputs to forward at v+1. -/
theorem Layer.pair (layer : Layer M src h v a) (hv : v < h)
    (b : Nat) (hb : b < 2^(h-(v+1))) :
    let p := src+2*(b*2^(v+1))
    let lo := forward v (fun j => a (b*2^(v+1)+j))
    let hi := forward v (fun j => a (b*2^(v+1)+(2^v+j)))
    (∀ i < 2^v, rdE2 M (p+2*i) = lo i) ∧
    (∀ i < 2^v, rdE2 M (p+2*2^v+2*i) = hi i) := by
  have he : 2^(h-v) = 2^(h-(v+1))*2 := by
    rw [← pow_succ,show h-(v+1)+1 = h-v by omega]
  have h0 : (2*b)*2^v = b*2^(v+1) := by rw [pow_succ]; ring
  have h1 : (2*b+1)*2^v = b*2^(v+1)+2^v := by rw [Nat.succ_mul,h0]
  constructor
  · intro i hi
    have e := layer (2*b) (by omega) i hi
    rw [h0,mul_add,← Nat.add_assoc] at e
    exact e
  · intro i hi
    have e := layer (2*b+1) (by omega) i hi
    rw [h1,mul_add,mul_add] at e
    simpa only [Nat.add_assoc] using e

/-- The blockwise merge equations suffice for the next layer without
any assumption on cells outside the destination. -/
theorem Layer.of_merges (read : ∀ b < 2^(h-(v+1)),
    let p := src+2*(b*2^(v+1))
    let lo := forward v (fun j => a (b*2^(v+1)+j))
    let hi := forward v (fun j => a (b*2^(v+1)+(2^v+j)))
    ∀ i < 2^(v+1), rdE2 M (p+2*i) = merge v lo hi i) :
    Layer M src h (v+1) a := by
  intro b hb i hi
  rw [mul_add,← Nat.add_assoc,forward]
  exact read b hb i hi

end Lvm6.Balanced.Basis
