import PackedExtTailWalk

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

open LeanVM.Parameters

theorem lastPre_wf : WF lastPre ∧ Lo lastPre ∧ NoLoopT lastPre := by
  simp only [lastPre,reload,WF,Lo,NoLoopT,List.mem_singleton,forall_eq,Prim.dst]; decide

theorem lastPre_sem (I : Array Word) (s : St) (inv : X.Inv s.M) (pL : Nat)
    (bound : pL < 2^64) (slot : rd s.M pLSlot = toWord pL) :
    let t := semXIR I lastPre s
    rd t.M rP = toWord (pL+1) ∧ rd t.M rN = I.getD pL 0 := by
  let u := semXIR I (reload pLSlot rP) s
  obtain ⟨hu,fr⟩ := reload_sem I s inv pLSlot rP (by decide) (by decide) (by decide) (by decide)
  have read : rd u.M rP = toWord pL := (fr rP (by decide)).trans ((ite_eq_left rfl).trans slot)
  have one : rd u.M cOne = 1 := hu.2 0 (by decide)
  have hp : rP < u.M.size := lt_of_lt_of_le (by decide) hu.1
  have hn : rN < u.M.size := lt_of_lt_of_le (by decide) hu.1
  let m := u.M.setIfInBounds rN (I.getD (rd u.M rP).toNat 0)
  have size : rP < m.size := by unfold m; rw [size_set]; exact hp
  have pm : rd m rP = toWord pL := (rd_set_ne (by decide : rN ≠ rP)).trans read
  have om : rd m cOne = 1 := (rd_set_ne (by decide : rN ≠ cOne)).trans one
  change rd (m.setIfInBounds rP (rd m rP + rd m cOne)) rP = toWord (pL+1) ∧
    rd (m.setIfInBounds rP (rd m rP + rd m cOne)) rN = I.getD pL 0
  rw [rd_set_self size,rd_set_ne (by decide : rP ≠ rN),pm,om]
  constructor
  · exact add_one_toWord _
  · unfold m; rw [rd_set_self hn,read,toNat_toWord bound]

end Packed674.Machine
