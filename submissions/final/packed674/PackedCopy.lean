import PackedFetch
import DomainBridge
import Lvm6XReadG

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Lvm6.Balanced Multiproof.TruncatedMerkle
set_option maxRecDepth 4000

theorem row_le (a : ByteArray) (i : Nat) (hi : i+8 ≤ a.size) :
    little a i 8 = Wire.le a i 8 := by
  have step (j : Nat) (h : j < 8) :
      a[i+j]!.toNat * 256^j = ((a[i+j]?.getD 0).toNat <<< (8*j)) := by
    have hj : i+j < a.size := by omega
    rw [getElem!_pos a _ hj,getElem?_pos a _ hj,Option.getD_some,Nat.shiftLeft_eq,
      pow_mul,show (2 : Nat)^8 = 256 by decide]
  change little a i 8 = Wire.le a i 8
  simp only [little,Wire.le,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind]
  change [0,1,2,3,4,5,6,7].foldl (fun x j => x + a[i+j]!.toNat * 256^j) 0 =
    [0,1,2,3,4,5,6,7].foldl (fun x j => x + ((a[i+j]?.getD 0).toNat <<< (8*j))) 0
  simp only [List.foldl_cons,List.foldl_nil,step 0 (by decide),step 1 (by decide),
    step 2 (by decide),step 3 (by decide),step 4 (by decide),step 5 (by decide),
    step 6 (by decide),step 7 (by decide)]

theorem payload_word (row hdr : ByteArray) (hs : row.size = 256) (j : Nat) (hj : j < 32) :
    (packBytes (row ++ hdr).data.toList).getD j 0 =
      (little row (8*j) 8).toUInt64.toBitVec := by
  have ht : (row ++ hdr).data.toList.take (8*32) = row.data.toList := by
    rw [ByteArray.data_append,Array.toList_append]
    have hlen : row.data.toList.length = 8*32 := by rw [Array.length_toList]; exact hs
    exact hlen ▸ List.take_left
  rw [← cr_pk_take8 _ hj,ht,cr_pk_getD',row_le _ _ (by omega),DomainLog.le8 _ _ (by omega)]
  rfl

-- The destination register is set by the row selector. Only copy
-- payload words, excluding the query's five-byte node suffix.
def copyRow : XIR :=
  .seq (.blk [.op .or crQe crQn crQn]) (crCopyG 0 32)

theorem copy_static (t : Nat) :
    WF copyRow ∧ NoLoopT copyRow ∧ hasOut copyRow = false ∧
    sizeIR copyRow ≤ 80 ∧ cost copyRow t ≤ 1024 := by
  simp +decide [copyRow,crCopyG,crZeroG,crZeroBody,crCopyBody,WF,NoLoopT,Writes,cost,blkSteps]

theorem copy_sem {c : Digest} {π : Proof} {L : Log} (r : Reader c π L)
    (s : St) (hm : Inv s.M) (dst : Nat) (ha : regs ≤ dst)
    (ha' : dst + 34 < 2^64) (hsz : dst + 32 ≤ s.M.size)
    (hw : rd s.M crWA = toWord dst) (k : Nat) (hk : k < L.length)
    (hx : rd s.M crX = toWord (posE4 r.start L k))
    (hn : rd s.M crQn = toWord L[k].1.size)
    (row hdr : ByteArray) (he : L[k].1 = row ++ hdr) (hs : row.size = 256) :
    let t := semXIR (crTape c π L) copyRow s
    Inv t.M ∧ rd t.M crWA = toWord (dst+32) ∧
      (∀ j < 32, rd t.M (dst+j) = (little row (8*j) 8).toUInt64.toBitVec) ∧
      (∀ y, regs ≤ y → (y < dst ∨ dst+32 ≤ y) → rd t.M y = rd s.M y) := by
  let I := crTape c π L
  let a := XIR.blk [.op .or crQe crQn crQn]
  have wf : WF a := by simp +decide [a,WF]
  have fr (x : Nat) (hne : x ≠ crQe) : rd (semXIR I a s).M x = rd s.M x := by
    simp [a,semXIR,runPrims,Prim.run,rd_set_ne,Ne.symm hne]
  have hq : rd (semXIR I a s).M crQe = toWord L[k].1.size := by
    have := hm.1
    simp only [a,semXIR,runPrims,List.foldl,Prim.run,rd_set_self
      (show crQe < s.M.size by unfold crQe regs at *; omega),hn,or_self_eval]
  obtain ⟨words,other,inv,next,_⟩ := crCopyG_sem I (semXIR I a s) (inv_sem I wf hm)
    (z := 0) (occ := 32) (a := dst) (r.dom.hq _ (List.getElem_mem hk)) (by decide)
    ha ha' (by rw [size_sem]; exact hsz) ((fr crX (by decide)).trans hx) hq
    ((fr crWA (by decide)).trans hw)
  dsimp only [copyRow,semXIR_seq]
  refine ⟨inv,next,?_,?_⟩
  · intro j hj
    have h := words j hj
    simp only [crCpRowG,Nat.not_lt_zero,ite_false,Nat.sub_zero] at h
    rw [cr_cpW_entry r.dom hk,crLeafW,Option.getD_some,xQb,he,payload_word row hdr hs j hj] at h
    exact h
  · intro y hy ho
    exact (other y hy ho).trans (fr y (by unfold regs at hy; unfold crQe; omega))
end Packed674.Layer
