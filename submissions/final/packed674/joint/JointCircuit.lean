import JointStack
import Lvm6NodeBThm

/-! The terminal sponge uses the 21-bit stack and the six four-round segments.
    The two streams keep their typed layouts. Only the sponge view removes
    the second trace tag and both old padding regions. -/
namespace Packed674.JointInner.Circuit

open RecursionFast LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.KeccakGkr (inState laneWord roundsFrom)
open Lvm.KSponge Lvm6 Lvm6.SPB Lvm6.Tower32

set_option autoImplicit false
set_option maxRecDepth 8192

def cont (r : Nat) := decide ((0 < r ∧ r < 2752) ∨ (3151 < r ∧ r < 3183))

theorem cont_spec (r : Nat) : cont r = true ↔ Layout.continues r := by
  simp only [cont, decide_eq_true_eq]
  rfl

/-- Drop the tag of the second stream, shifting its lanes by one byte.
    Its old pad begins exactly at the byte needed for the joint 0x01. -/
def streamWord (q : Stack) (i : Nat) : K :=
  if i < 19758 then q (29 * 2^15 + i)
  else if i < 46782 then
    let j := 30 * 2^15 + (i - 19758)
    K.ofLane ((K.lane (q j) >>> 8) ^^^ (K.lane (q (j + 1)) <<< 56))
  else if i < 46784 then q (29 * 2^15 + (i - 27013))
  else 0

def msg (q : Stack) (r l : Nat) : K :=
  if r < 2752 then streamWord q (17*r+l)
  else if r < 3200 then xOfB q (60 + (r-2752)) l
  else if r < 3202 then xOfB q (1019 + (r-3200)) l
  else 0

def col (q : Stack) (idx : Nat) : K :=
  let r := idx % 4096
  let l := idx / 4096
  if l < 25 then
    (if cont r then yOfB q l (r-1) else 0) + (if l < 17 then msg q r l else 0)
  else q (r + 4096 * (l - 25))

structure Sponge (q : Stack) : Prop where
  mid : ∀ m < 5, ∀ r < 3328,
    inState 12 (col q) (m+1) r = roundsFrom (4*m) 4 (inState 12 (col q) m r)
  out : ∀ l < 25, ∀ r < 3328,
    yOfB q l r = laneWord (keccakF1600 (inState 12 (col q) 0 r)) l

/-- Complete unused rows virtually. No commitment is read for an inactive output. -/
def Y (q : Stack) (r l : Nat) : K :=
  if r < 3328 then yOfB q l r
  else laneWord (keccakF1600 (inState 12 (col q) 0 r)) l

theorem spongeRel {q : Stack} (s : Sponge q) :
    Lvm.KG.SpongeRel 12 (col q) (Y q) (msg q) cont where
  out i _ l hl := by
    unfold Y
    split
    · exact s.out l hl i ‹_›
    · rfl
  link i hi l hl := by
    have hr : (i + 2^12*l) % 4096 = i := by omega
    have hs : (i + 2^12*l) / 4096 = l := by omega
    simp only [col, hr, hs, hl, ↓reduceIte]
    by_cases h : cont i = true
    · have hlt : i-1 < 3328 := by
        simp only [cont, decide_eq_true_eq] at h
        omega
      simp only [h, Y, hlt, ↓reduceIte]
    · simp [h]
  cont0 := rfl

def st (q : Stack) := Lvm.KG.yState (Y q)

theorem trace_digest {q : Stack} (s : Sponge q)
    (hp : PadOk (Lvm.KG.msgBytes (msg q)) 374255) :
    stDigest (st q 2751) =
      keccakDigest (streamOf (Lvm.KG.msgBytes (msg q)) 374255) := by
  have hh : ∀ i, 0 < i → i < nBlk 374255 → cont (0+i) = true := by
    intro i hi hu
    change i < 2752 at hu
    simp [cont, hi, hu]
  have hs := Lvm.KG.sponge_segment 12 _ _ _ _ (spongeRel s) 0 374255
    (by decide) rfl hh (by simpa only [zero_add] using hp)
  simpa only [zero_add, st, show nBlk 374255 - 1 = 2751 by decide] using hs

theorem sig_row {q : Stack} (s : Sponge q) (r : Nat) (hr : r < 450) :
    BlockPerm (xorMsg (if 400 ≤ r ∧ r < 431 then st q (2752+r-1) else zeroSt)
      (Lvm.KG.msgBytes (msg q) (2752+r))) (st q (2752+r)) := by
  have h := Lvm.KG.row_perm 12 _ _ _ _ (spongeRel s) (i := 2752+r) (by omega)
  have hc : cont (2752+r) = true ↔ 400 ≤ r ∧ r < 431 := by
    simp only [cont, decide_eq_true_eq]
    omega
  simpa only [Lvm.KG.prevState, hc, st] using h

end Packed674.JointInner.Circuit
