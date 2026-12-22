import PackedExtTransform
import PackedEligibility

namespace Packed674.Machine.Transfer
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000

-- Strided transport serves both the layer transpose and child installation.
structure Layout where
  src : Nat
  dst : Nat
  stride : Nat
  step : Nat
  count : Nat
  zero : Bool := false

variable (b : Layout)
def origin (i : Nat) := b.src + b.stride*i
def address (i : Nat) := b.dst + b.step*i
def value (M : Mem) (i : Nat) : Word := if b.zero then 0 else rd M (origin b i)
structure Fits : Prop where
  low : regs ≤ b.dst
  pos : 0 < b.step
  apart : address b b.count ≤ b.src
  high : origin b b.count < XB.mem6B

def start : XIR := .blk [
  .const 199 (toWord b.src),.const 200 (toWord b.dst),.const 197 (toWord b.count)]

def advance : XIR := .blk [
  .const 201 (toWord b.stride),.const 202 (toWord b.step),
  .op .add 199 199 201,.op .add 200 200 202]

def fetch : XIR := if b.zero then .blk [.const 198 0] else .load 198 199
def body : XIR := .seq (fetch b) (.seq (.store 200 198) (advance b))
def copy : XIR := .seq (start b) (.loopK 196 197 (toWord b.count) (body b))

theorem static (t : Nat) (hn : b.count < 2^64) :
    WF (copy b) ∧ NoLoopT (copy b) ∧ hasOut (copy b) = false ∧
    sizeIR (copy b) ≤ 48 ∧ cost (copy b) t ≤ 32 + 32*b.count ∧
    ∀ z, 202 < z → ¬ Writes (copy b) z := by
  cases h : b.zero <;>
    simp [copy,start,body,fetch,h,advance,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,
      Writes,cTmp,regs,toNat_toWord hn] <;> constructor <;> first | omega | intro z hz; omega

theorem advance_sem (I : Array Word) (s : St) (hs : X.Inv s.M) (i : Nat)
    (src : rd s.M 199 = toWord (origin b i)) (dst : rd s.M 200 = toWord (address b i)) :
    let t := semXIR I (advance b) s
    X.Inv t.M ∧ rd t.M 199 = toWord (origin b (i+1)) ∧ rd t.M 200 = toWord (address b (i+1)) ∧
    ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  have hw : WF (advance b) := by simp +decide [advance,WF,Prim.dst]
  refine ⟨inv_sem I hw hs,?_,?_,hframe I _ s (by simp [advance,Lo,Prim.dst,regs])⟩ <;>
    rw [advance,kc_blk_rd (by simp [Prim.dst]) I s hs.1] <;>
    simp [kcEval,kcStep,upd,src,dst,add_toWord,origin,address,Nat.mul_succ,Nat.add_assoc]

structure Moving (M : Mem) (i : Nat) (s : St) : Prop where
  inv : X.Inv s.M
  size : s.M.size = M.size
  src : rd s.M 199 = toWord (origin b i)
  dst : rd s.M 200 = toWord (address b i)
  written : ∀ j < i, rd s.M (address b j) = value b M j
  keep : ∀ z, regs ≤ z → (∀ j < i, z ≠ address b j) → rd s.M z = rd M z

theorem entry (M : Mem) (t : St) (ht : X.Inv t.M) (hsize : t.M.size = M.size)
    (ha : rd t.M 199 = toWord b.src) (hb : rd t.M 200 = toWord b.dst)
    (hf : ∀ z, regs ≤ z → rd t.M z = rd M z) :
    Moving b M 0 ⟨entryK 196 197 (toWord b.count) t.M,t.o⟩ := by
  refine ⟨inv_entryK ht (by decide),?_,?_,?_,fun _ hi => False.elim (by omega),?_⟩
  · simp only [size_entryK,hsize]
  · rw [entryK_frame _ (by decide) (by decide)]; simpa [origin] using ha
  · rw [entryK_frame _ (by decide) (by decide)]; simpa [address] using hb
  · intro z hz _
    rw [entryK_frame _ (by unfold regs at hz; omega) (by unfold regs at hz; unfold cTmp; omega)]
    exact hf z hz

theorem start_sem (I : Array Word) (s : St) (hs : X.Inv s.M) :
    let t := semXIR I (start b) s
    X.Inv t.M ∧ rd t.M 197 = toWord b.count ∧
      Moving b s.M 0 ⟨entryK 196 197 (toWord b.count) t.M,t.o⟩ := by
  let t := semXIR I (start b) s
  have hw : WF (start b) := by simp +decide [start,WF,Prim.dst]
  have ht := inv_sem I hw hs
  have hv : rd t.M 199 = toWord b.src ∧ rd t.M 200 = toWord b.dst ∧
      rd t.M 197 = toWord b.count := by
    unfold t start
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
  exact ⟨ht,hv.2.2,entry b s.M t ht (size_sem I (start b) s) hv.1 hv.2.1
    (hframe I (start b) s (by simp [start,Lo,Prim.dst,regs]))⟩

theorem fetch_sem (I : Array Word) (s : St) (hs : X.Inv s.M) (i : Nat)
    (src : rd s.M 199 = toWord (origin b i)) (bound : origin b i < 2^64) :
    let t := semXIR I (fetch b) s
    rd t.M 198 = value b s.M i ∧ (∀ z, z ≠ 198 → rd t.M z = rd s.M z) ∧ X.Inv t.M := by
  unfold fetch value
  split
  · refine ⟨?_,?_,inv_sem I (by simp +decide [WF,Prim.dst]) hs⟩ <;>
      rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1] <;> simp [kcEval,kcStep,upd]
    intro z h; simp [h]
  · exact load_sem I s hs (d := 198) (by decide) (by decide) src bound

end Packed674.Machine.Transfer
