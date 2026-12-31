import ExtractOpening76Offset

namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000


def mergeBits (w dest : Nat) : List Prim :=
  [.op .shr 216 216 213, .op .shl 217 217 215, .const 218 1, .op .shl 217 217 218,
    .op .add 216 216 217, .const 218 (toWord (2^w-1)), .op .and 216 216 218,
    .const 219 (toWord dest)]

def readBits (w dest : Nat) : XIR :=
  .seq (.input 216 212) (.seq (.input 217 214) (.blk (mergeBits w dest)))

theorem read_static (w dest : Nat) : WF (readBits w dest) ∧ NoLoopT (readBits w dest) ∧
    hasOut (readBits w dest) = false ∧ LoK (readBits w dest) ∧
    sizeIR (readBits w dest) ≤ 30 ∧ ∀ t, cost (readBits w dest) t ≤ 36 := by
  simp +decide [readBits,mergeBits,WF,NoLoopT,hasOut,LoK,sizeIR,cost,blkSteps,Prim.dst,regs]

theorem merge_exact (a b : Word) (s : Nat) (hs : s < 64) :
    (a >>> (s%64)) + ((b <<< ((63-s)%64)) <<< (1:Nat)) =
      if s = 0 then a else (a >>> s) + (b <<< (64-s)) := by
  rw [← BitVec.shiftLeft_add,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt (by omega : 63-s < 64),
    show 63-s+1 = 64-s by omega]
  split
  next hz => rw [hz,BitVec.ushiftRight_zero,BitVec.shiftLeft_eq_zero (by decide),BitVec.add_zero]
  next => rfl

theorem read_exact (I : Array Word) (s : St) (hs : X.Inv s.M) (a w dest : Nat)
    (pos : 0 < w) (width : w ≤ 64)
    (h : (rd s.M 212).toNat = 5+a/64 ∧ (rd s.M 214).toNat = 5+a/64+1 ∧
       (rd s.M 213).toNat = a%64 ∧ (rd s.M 215).toNat = 63-a%64) :
    let t := semXIR I (readBits w dest) s
    rd t.M 219 = toWord dest ∧ rd t.M 216 = restoredValue I a w := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have room : 256 ≤ s.M.size := hs.1
  dsimp only [readBits,mergeBits,semXIR,runPrims,List.foldl_cons,List.foldl_nil,Prim.run]
  simp (disch := first | decide | (simp only [size_set]; omega) | omega) only
    [true_and,rd_set_self,rd_set_ne,XOp.eval,h₁,h₂,h₃,h₄]
  rw [restoredValue,ite_eq_right (by omega),ite_eq_right (by omega)]
  exact congrArg (· &&& toWord (2^w-1)) (merge_exact _ _ _ (Nat.mod_lt _ (by decide)))

def storeBits (i w dest : Nat) : XIR :=
  .seq (location i) (.seq (readBits w dest) (.store 219 216))

theorem store_static (i w dest : Nat) : WF (storeBits i w dest) ∧ NoLoopT (storeBits i w dest) ∧
    hasOut (storeBits i w dest) = false ∧ sizeIR (storeBits i w dest) ≤ 250 ∧
    ∀ t, cost (storeBits i w dest) t ≤ 250 := by
  obtain ⟨a,b,c,_,x,y⟩ := location_static i
  obtain ⟨d,e,f,_,v,w'⟩ := read_static w dest
  refine ⟨⟨a,d,by simp +decide [WF]⟩,⟨b,e,by simp [NoLoopT]⟩,?_,?_,?_⟩
  · simp [storeBits,hasOut,c,f]
  · simp only [storeBits,sizeIR]; omega
  · intro j
    specialize y j
    specialize w' j
    simp only [storeBits,cost]; omega

theorem store_bits (c : Digest) (p : Proof) (L : Log) (s : St)
    (hp : 19638 ≤ p.size) (cap : p.size ≤ 8*outCap)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size) (i w dest : Nat)
    (pos : 0 < w) (width : w ≤ 64) (fit : i+w ≤ 472)
    (low : regs ≤ dest) (high : dest < XB.mem6B) :
    let t := semXIR (extractorInput c p L).toArray (storeBits i w dest) s
    rd t.M dest = toWord (_root_.Trial.number (tail59 p) / 2^i % 2^w) ∧
    ∀ z, regs ≤ z → z ≠ dest → rd t.M z = rd s.M z := by
  let I := (extractorInput c p L).toArray
  let u := semXIR I (location i) s
  let v := semXIR I (readBits w dest) u
  have hu : X.Inv u.M := inv_sem _ (location_static _).1 hs
  have hv : X.Inv v.M := inv_sem _ (read_static ..).1 hu
  obtain ⟨addr,word⟩ := read_exact I u hu (8*(p.size-59)+i) w dest pos width
    (location_read c p L s hs hp cap i (by omega))
  obtain ⟨hit,other,_⟩ := store_sem I v hv (by decide) (by decide : 216 ≠ cTmp) addr low
    (high.trans (by decide)) (by unfold v u; rw [size_sem,size_sem]; exact high.trans_le hz)
  dsimp only [storeBits,semXIR_seq]
  refine ⟨hit.trans (word.trans (suffix_extract c p L hp i w pos width fit)),?_⟩
  intro z hr hn
  exact (other z hn (by unfold regs at hr; unfold cTmp; omega)).trans
    ((hframeK I _ u (read_static w dest).2.2.2.1 z hr).trans
      (hframeK I _ s (location_static i).2.2.2.1 z hr))

end Packed674.Columns14.PublicPrefix
