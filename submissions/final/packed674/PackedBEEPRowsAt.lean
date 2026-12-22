import PackedBEEPRows
import PackedBEEPPositions

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

def absorbed (q : ByteArray) := q.extract 32 (q.size-8)

theorem absorbed_group {L : Log} {c t : Cursor} {price : Nat} {r : FE2}
    (h : Success L (Wire.group price) c r t) : absorbed (groupSeg c t).query = c.pending := by
  have hn := (group_ok h).1
  have hs : (digestBytes c.st).size = 32 := c.st.size_toArray
  have sz : (c.pi.extract c.k (c.k+8)).size = 8 := by rw [ByteArray.size_extract]; omega
  simp only [absorbed,groupSeg,ByteArray.size_append,hs,sz]
  rw [ByteArray.extract_append_right_exact _ _ _ _ hs.le,hs,Nat.sub_self,
    show 32+(c.pending.size+8)-8-32 = c.pending.size by omega,
    ByteArray.extract_append_left_exact _ _ _ _ le_rfl,ByteArray.extract_zero_size]

variable {L t : Log} {p m : Nat} {k : Fin 3} {s : Digest} {v : Proof}
    {st z : Wire.State} {c w : Cursor} {e : Early}

def rowsAt (k : Fin 3) (x : Position k → Word) (q : ByteArray) (t : Log) :=
  rowInputs x (challengesAt t (blockIndex k)) (positionsAt t (drawIndex k) (tree k)) (absorbed q) #[]

theorem Trail.rowsAt (h : Trail L v t m s) (clean : ¬FullBad L)
    (x : Position k → Word) (early : (tree k == .last) = false)
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (cap : Captured L v (blockIndex k) e.block.challenges)
    (late : blockIndex k+17 ≤ m) (afterDraw : drawIndex k+((tree k).extra+1) ≤ m)
    (endAt : At L v (drawIndex k+((tree k).extra+1)) e.groupStart.st)
    (run : EarlyRun L k st z c w e) :
    Chain.rowsAt k x (groupSeg e.groupStart w).query t = e.rows := by
  obtain ⟨n,auth⟩ := run.authLink
  obtain ⟨_,_,_,d,ps,u,_,draw,len,uk,up,ev⟩ := auth_rows auth run.auth.anchor
  obtain ⟨pos,buf⟩ := auth_offsets auth
  rw [rowBytes,early,ite_eq_right (by decide : ¬ false = true)] at pos
  rw [early,ite_eq_right (by decide : ¬ false = true),pos] at buf
  have read := rowInputs_eq x early consistent ev
  rw [up,uk,len] at read
  rw [Chain.rowsAt,h.challengesAt late cap,h.positionsAt clean afterDraw endAt draw,
    absorbed_group run.group,buf]
  exact read

end
end Packed674.Machine.Chain
