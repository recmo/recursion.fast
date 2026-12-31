import ExtractOpening76Read

namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000


-- Eight words from the compressed 59-byte disclosure, followed by
-- both decompressed four-word starting digests for the public chains.
def bit (j : Nat) := if j < 8 then 64*j-32 else startWord (j-8)
def width (j : Nat) := if j < 8 then (if j = 0 then 32 else if j = 7 then 56 else 64)
  else startBits (j-8)
def slot (j : Nat) := denseBase + 2032 + (if j < 8 then j else j+8)

def fill : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (fill n) (storeBits (bit n) (width n) (slot n))

theorem fill_static (n : Nat) : WF (fill n) ∧ NoLoopT (fill n) ∧ hasOut (fill n) = false ∧
    sizeIR (fill n) ≤ n*251+1 ∧ ∀ t, cost (fill n) t ≤ n*251+4 := by
  induction n with
  | zero => simp [fill,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps]
  | succ n ih =>
    obtain ⟨a,b,c,x,y⟩ := ih
    obtain ⟨d,e,f,v,w⟩ := store_static (bit n) (width n) (slot n)
    rw [fill]
    refine ⟨⟨a,d⟩,⟨b,e⟩,?_,?_,?_⟩
    · simp [hasOut,c,f]
    · rw [sizeIR]; omega
    · intro t; specialize y t; specialize w t; rw [cost]; omega

theorem fill_read (c : Digest) (p : Proof) (L : Log) (s : St)
    (hp : 19638 ≤ p.size) (cap : p.size ≤ 8*outCap)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size) (n : Nat) (hn : n ≤ 16) :
    let t := semXIR (extractorInput c p L).toArray (fill n) s
    (∀ i < n, rd t.M (slot i) =
      toWord (_root_.Trial.number (tail59 p) / 2^(bit i) % 2^(width i))) ∧
    ∀ z, regs ≤ z → (z < denseBase+2032 ∨ denseBase+2056 ≤ z) → rd t.M z = rd s.M z := by
  induction n with
  | zero =>
    simp [fill,semXIR,runPrims]
  | succ n ih =>
    let u := semXIR (extractorInput c p L).toArray (fill n) s
    have hu : X.Inv u.M := inv_sem _ (fill_static _).1 hs
    have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
    have valid : 0 < width n ∧ width n ≤ 64 ∧ bit n + width n ≤ 472 := by
      have hi : n < 16 := by omega
      interval_cases n <;> decide
    have place : regs ≤ denseBase ∧ denseBase+2056 ≤ XB.mem6B := by decide
    have pos : denseBase+2032 ≤ slot n ∧ slot n < denseBase+2056 := by unfold slot; split <;> omega
    obtain ⟨put,frame⟩ := store_bits c p L u hp cap hu zu (bit n) (width n) (slot n)
      valid.1 valid.2.1 valid.2.2 (by omega) (by omega)
    obtain ⟨data,keep⟩ := ih (by omega)
    rw [fill,semXIR_seq]
    refine ⟨?_,fun z hz' h => (frame z hz' (by omega)).trans (keep z hz' h)⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · exact put
    · have hlt : slot i < slot n := by unfold slot; split_ifs <;> omega
      exact (frame _ (by unfold slot; omega) hlt.ne).trans (data i h)

end Packed674.Columns14.PublicPrefix
