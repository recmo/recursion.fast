import PackedExtInitScan
import PackedBEEPBuildLower

namespace Packed674.Machine.Cascade
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning Layer DomainLog
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {c : Digest} {π : Proof} {L : Log} {r : Reader c π L} {e : BEEP.Execution}
  {M N : Mem} {n m : Nat} {k : Fin 3}

-- n unread headers and m unscanned domains remain in reverse execution order.
def Held (n m z : Nat) : Prop :=
  z = pLSlot ∨ XB.mem6B ≤ z ∨ (2^32 ≤ z ∧ z < DomainLog.base m) ∨
    (headerAddr 0 ≤ z ∧ z < headerAddr 0 + 8*n) ∨
    (challenge 0 0 ≤ z ∧ z < RowFold.coeffBase)

def Fixed (n m : Nat) (M N : Mem) := ∀ z, Held n m z → rd N z = rd M z

def Clear (k : Fin 3) (M : Mem) :=
  ∀ g < groups k.val, rd M (DomainLog.slot k.val g + 4) = 0

def Points (k : Fin 3) (L : Log) (M : Mem) :=
  ∀ j : Position k, DomainLog.point M k.val j.val = ((tree k).point j.val).runLog L

structure Carry (n m : Nat) (r : Reader c π L) (e : BEEP.Execution) (M : Mem) : Prop where
  mem : XB.mem6B ≤ M.size
  roots : ∀ i : Fin 3, i.val < n → BeforeRoot i r M
  clear : ∀ i : Fin 3, i.val < m → Clear i M
  first : Challenges 0 e.first.block.challenges M
  middle : Challenges 1 e.middle.block.challenges M
  last : Challenges 2 e.last.challenges M

theorem Held.bounds {z : Nat} (a : Held n m z) (hn : n ≤ 3) (hm : m ≤ 3) :
    regs ≤ z ∧ (z < RowFold.coeffBase ∨ XB.mem6B ≤ z) ∧ Persistent z := by
  unfold Held at a
  unfold Persistent
  have b : regs ≤ pLSlot ∧ pLSlot < 2^32 ∧ 2^32 < Rows.countAddr ∧
      DomainLog.base 3 ≤ Rows.countAddr ∧ Rows.positions+65554 ≤ headerAddr 0 ∧
      headerAddr 0 + 24 ≤ challenge 0 0 ∧ challenge 0 0 < RowFold.coeffBase ∧
      Rows.countAddr < headerAddr 0 ∧ Rows.countAddr < RowFold.coeffBase ∧ RowFold.coeffBase ≤ Samples.base ∧
      Samples.base < XB.mem6B := by decide
  unfold DomainLog.base at a b
  omega

theorem Fixed.challenges {cs : Array (FE2 × FE2)} (f : Fixed n m M N)
    (a : Challenges k cs M) : Challenges k cs N := by
  refine ⟨a.1,fun j hj => ?_⟩
  have lo : challenge 0 0 ≤ challenge k j := by unfold challenge; simp; omega
  have hi : challenge k j + 3 < RowFold.coeffBase := by
    unfold challenge RowFold.coeffBase
    have := k.isLt
    have lim : rounds k = 4 := by fin_cases k <;> decide
    omega
  have h (z : Nat) (l : challenge k j ≤ z) (u : z ≤ challenge k j + 3) :=
    f z (.inr (.inr (.inr (.inr ⟨by omega,by omega⟩))))
  exact ⟨(rdE2_of_frame (h _ (by omega) (by omega)) (h _ (by omega) (by omega))).trans (a.2 j hj).1,
    (rdE2_of_frame (h _ (by omega) (by omega)) (h _ (by omega) (by omega))).trans (a.2 j hj).2⟩

theorem Carry.keep {n' m' : Nat} (a : Carry n m r e M) (hn : n' ≤ n) (hm : m' ≤ m)
    (sz : N.size = M.size) (f : Fixed n' m' M N) : Carry n' m' r e N := by
  have hz : XB.mem6B ≤ N.size := sz.symm ▸ a.mem
  refine ⟨hz,?_,?_,f.challenges a.first,f.challenges a.middle,f.challenges a.last⟩
  · intro l hl
    have p := a.roots l (hl.trans_le hn)
    refine ⟨hz,p.base,p.slot,(f _ (.inl p.slot)).trans p.ptr,?_,?_⟩
    · intro i hi
      exact (f _ (.inr (.inl (by rw [p.base]; omega)))).trans (p.index i hi)
    · exact (f _ (.inr (.inr (.inr (.inl (by unfold headerAddr; simp; omega)))))).trans p.sep
  · intro l hl g hg
    have hg' := hg.trans_le (groups_le _)
    exact (f _ (.inr (.inr (.inl (by unfold DomainLog.slot DomainLog.base; omega))))).trans
      (a.clear l (hl.trans_le hm) g hg)

theorem Carry.retain (a : Carry k.val k.val r e M) (sz : N.size = M.size)
    (h : Retains M N) : Carry k.val k.val r e N :=
  a.keep le_rfl le_rfl sz fun z hz => h z (hz.bounds k.isLt.le k.isLt.le).2.2

end Packed674.Machine.Cascade
