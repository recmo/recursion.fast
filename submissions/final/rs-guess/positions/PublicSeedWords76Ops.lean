import PublicSeedWords76Math

namespace Packed674.Columns14.PublicSeedWords
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open PublicPrefix (tail59 tail_size number_le pack_at mix_limbs)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

def fetch (d i : Nat) : XIR :=
  if i < 5 then .blk [.const d (toWord (headNum * 2^32 / 2^(64*i)))]
  else if i < 9 then .seq (.blk [.const d (toWord (i-5))]) (.input d d)
  else .seq (.blk [.const d (toWord (denseBase+2032))]) (.load d d)

theorem fetch_static (d i : Nat) (hd : d = 216 ∨ d = 217) :
    WF (fetch d i) ∧ NoLoopT (fetch d i) ∧ hasOut (fetch d i) = false ∧
    Lo (fetch d i) ∧ ¬Writes (fetch d i) (if d = 216 then 217 else 216) ∧
    sizeIR (fetch d i) ≤ 4 ∧ ∀ t, cost (fetch d i) t ≤ 4 := by
  unfold fetch
  rcases hd with rfl | rfl <;> split_ifs <;>
    simp +decide [WF,NoLoopT,hasOut,Lo,Writes,Prim.dst,regs,sizeIR,cost,blkSteps] <;> omega

theorem fetch_sem (c : Digest) (p : Proof) (L : Log) (s : St) (hs : X.Inv s.M)
    (low : rd s.M (denseBase+2032) = toWord (_root_.Trial.number (tail59 p) % 2^32))
    (d i : Nat) (hd : d = 216 ∨ d = 217) :
    (rd (semXIR (crTape c p L) (fetch d i) s).M d).toNat =
      limb headNum (ofLE (digestBytes c).data.toList) (ofLE (tail59 p).data.toList) i := by
  have room : 256 ≤ s.M.size := hs.1
  unfold fetch limb
  split_ifs
  · simp only [semXIR,runPrims,List.foldl_cons,List.foldl_nil,Prim.run,rd_set_self (by omega : d < s.M.size)]
    rfl
  · have hi : i-5 < 4 := by omega
    simp (disch := first | decide | (simp only [size_set]; omega) | omega) only
      [semXIR,runPrims,List.foldl_cons,List.foldl_nil,Prim.run,rd_set_self]
    rw [toNat_toWord (by omega),input_digest _ _ _ _ hi,
      pack_at _ _ (by rw [show (digestBytes c).size = 32 from c.size_toArray];omega)]
  · have big : 256 ≤ denseBase := by decide
    simp (disch := first | decide | (simp only [size_set]; omega) | omega) only
      [semXIR,runPrims,List.foldl_cons,List.foldl_nil,Prim.run,rd_set_self,toNat_toWord (by decide : denseBase+2032 < 2^64),rd_set_ne]
    rw [low,number_le,toNat_toWord (by omega)]

def combine (i : Nat) : List Prim :=
  [.const 218 32, .op .shr 216 216 218, .op .shl 217 217 218,
    .op .add 216 216 217, .const 219 (toWord (denseBase+2024+i))]

def write (i : Nat) : XIR :=
  .seq (fetch 216 i) (.seq (fetch 217 (i+1)) (.seq (.blk (combine i)) (.store 219 216)))

theorem write_static (i : Nat) :
    WF (write i) ∧ NoLoopT (write i) ∧ hasOut (write i) = false ∧
    sizeIR (write i) ≤ 32 ∧ ∀ t, cost (write i) t ≤ 32 := by
  obtain ⟨a,b,c,_,_,x,y⟩ := fetch_static 216 i (.inl rfl)
  obtain ⟨d,e,f,_,_,u,v⟩ := fetch_static 217 (i+1) (.inr rfl)
  refine ⟨⟨a,d,by simp +decide [WF,combine,Prim.dst]⟩,⟨b,e,by simp [NoLoopT]⟩,?_,?_,?_⟩
  · simp [write,hasOut,c,f]
  · simp [write,sizeIR,combine,blkSteps]; omega
  · intro j
    specialize y j
    specialize v j
    simp [write,cost,combine,blkSteps]; omega

theorem mix (a b : Word) :
    ((a >>> (32:Nat)) + (b <<< (32:Nat))).toNat =
    (a.toNat / 2^32 + b.toNat * 2^32) % 2^64 := by
  rw [BitVec.toNat_add,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,mul_comm]
  omega

end Packed674.Columns14.PublicSeedWords
