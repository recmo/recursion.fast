import LvmXKeccak
import PackedIndexKeys
import BipartiteRead

set_option maxRecDepth 5000
namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip

-- crP holds the physical heap index. Shifting removes the low path
-- bits at either of the two leaf depths.
def address (l : Layer) (shift : Nat) (tag : UInt8) : XIR := .blk [
  .const crK (toWord shift), .op .shr rHdr crP crK,
  .const crK (toWord 8), .op .shl rHdr rHdr crK,
  .const crK (toWord (tag.toNat + 256*(l.idx*2^29))), .op .add rHdr rHdr crK]

theorem address_static (l : Layer) (shift : Nat) (tag : UInt8) (t : Nat) :
    WF (l.address shift tag) ∧ NoLoopT (l.address shift tag) ∧
    sizeIR (l.address shift tag) = 11 ∧ cost (l.address shift tag) t = 11 ∧
    hasOut (l.address shift tag) = false ∧
    ∀ z, z ≠ crK → z ≠ rHdr → ¬ Writes (l.address shift tag) z := by
  simp [address,WF,NoLoopT,Prim.dst,crK,rHdr,hasOut,Writes,sizeIR,cost,blkSteps]
  grind

theorem address_sem (l : Layer) (I : Array Word) (s : St) (hs : Inv s.M)
    (p shift : Nat) (hp : p < l.count) (hshift : shift < 64)
    (hreg : rd s.M crP = toWord (l.leaf p)) :
    let i := l.leaf p / 2^shift
    rd (semXIR I (l.address shift (l.nodeTag i)) s).M rHdr =
      hdr5Word (l.nodeTag i) (l.idx * 2^29+i) := by
  have hb := (l.leaf_range p hp).2
  have hc : l.count ≤ 5242880 := by cases l <;> decide
  have hdiv := Nat.div_le_self (l.leaf p) (2^shift)
  have hn := node_range l (l.leaf p / 2^shift) (by omega)
  have h64 : l.leaf p < 2 ^ 64 := by omega
  have h8 : l.leaf p / 2^shift * 2^8 < 2^64 := by omega
  dsimp only
  rw [address,kc_blk_rd (by simp [Prim.dst,crK,rHdr]) I s hs.1]
  change XOp.add.eval (XOp.shl.eval (XOp.shr.eval (rd s.M crP) (toWord shift)) (toWord 8)) (toWord ((l.nodeTag (l.leaf p / 2^shift)).toNat + 256*(l.idx*2^29))) = _
  rw [hreg,shr_toWord h64 hshift,shl_toWord (by decide : 8 < 64) h8,add_toWord]
  unfold hdr5Word toWord
  rw [Nat.mod_eq_of_lt hn]
  apply congrArg (BitVec.ofNat 64)
  omega

end Packed674.Layer
