import JointFront

namespace Packed674.JointInner.Front
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6 Lvm6.X Lvm6.Whir Lvm6.Inner4Ary
open Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

theorem table_length (right : Bool) : (table right).length = 4 * (count right + 1) := by
  have item : ∀ i, (tabEnt4 (message right) i).length = 4 := by
    intro i; unfold tabEnt4; split <;> rfl
  unfold table tab4
  rw [List.length_flatMap]
  simp only [item, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]; ring

theorem fill_size (right : Bool) : sizeIR (fill right) ≤ 662 := by
  have hi := sizeIR_tcpMemIR (shift right + (if right then 6641 else 2381)) (FDep4.hi 0) 14
  have tail := sizeIR_tcpMemIR (shift right + (if right then 12146 else 7940)) FDep4.s 1034
  have cp : sizeIR (cpsIR (fillChTab4 (if right then 745 else 405) (if right then 799 else 459))) ≤ 600 := by
    cases right <;> decide +kernel
  cases right <;> simp only [fill, fillIR4, Bool.false_eq_true, ite_false, ite_true, sizeIR] at * <;> omega

theorem program_size (right : Bool) : sizeIR (front right) ≤ if right then 40000 else 25000 := by
  have idx : sizeIR (idxIR4 bX4 logWord) ≤ 1000 := by decide +kernel
  have sd : sizeIR sd6 ≤ 11 := by simp [sd6, sizeIR, blkSteps]
  have r0 := sizeIR_read4IR bX4 logWord (cap right 0) (wB4 0) 22 (if right then 768 else 784)
  have r1 := sizeIR_read4IR bX4 logWord (cap right 1) (wB4 1) 20 512
  have f := fill_size right
  simp only [front, sizeIR, sizeIR_chainIR, table_length, count, chainOKLeaf4.2.1, chainOKPure4.2.1]
  cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] at r0 ⊢ <;> omega

private theorem outs_of_hasOut_false : ∀ (p : XIR) (t : ℕ), hasOut p = false → outs p t = 0
  | .blk _, _, _ => rfl
  | .input _ _, _, _ => rfl
  | .load _ _, _, _ => rfl
  | .store _ _, _, _ => rfl
  | .out _, _, h => by simp [hasOut] at h
  | .seq p q, t, h => by
    simp only [hasOut, Bool.or_eq_false_iff] at h
    simp [outs, outs_of_hasOut_false p t h.1, outs_of_hasOut_false q t h.2]
  | .ite _ p q, t, h => by
    simp only [hasOut, Bool.or_eq_false_iff] at h
    simp [outs, outs_of_hasOut_false p t h.1, outs_of_hasOut_false q t h.2]
  | .loopK _ _ _ b, t, h => by
    simp only [hasOut] at h
    simp [outs, outs_of_hasOut_false b t h]
  | .loopT _ _ _ b, t, h => by
    simp only [hasOut] at h
    simp [outs, outs_of_hasOut_false b t h]

theorem no_output (right : Bool) (t : Nat) : outs (front right) t = 0 := by
  have ch : outs (chainIR logWord (count right) (table right) sd6) t = 0 :=
    outs_chainIR _ _ t _ (by simp [sd6, outs])
  have cp (i j : Nat) : outs (cpsIR (fillChTab4 i j)) t = 0 :=
    outs_of_hasOut_false _ t (hasOut_cpsIR _)
  simp only [front, outs, outs_idxIR4, ch, outs_read4IR, zero_add]
  cases right <;> simp [fill, fillIR4, outs, cp, outs_tcpMemIR]

theorem fill_cost (right : Bool) (t : Nat) : Lvm.X.cost (fill right) t ≤ 23000 := by
  have cp (i j : Nat) (hi : i < 1000) (hj : j < 1000) :
      Lvm.X.cost (cpsIR (fillChTab4 i j)) t ≤ 2000 :=
    (cost_cpsIR t _).trans (by rw [(fillChTab4_facts i j hi hj).1]; decide)
  have both (i j a b : Nat) (hi : i < 1000) (hj : j < 1000) :
      Lvm.X.cost (fillIR4 i j a b) t ≤ 23000 := by
    have := cp i j hi hj
    have u := cost_tcpMemIR a (FDep4.hi 0) 14 t (by decide)
    have v := cost_tcpMemIR b FDep4.s 1034 t (by decide)
    simp only [fillIR4, Lvm.X.cost]; omega
  unfold fill; split <;> exact both _ _ _ _ (by decide) (by decide)

theorem steps_bound (right : Bool) (t : Nat) : Lvm.X.cost (front right) t ≤ 2^40 + 4000*t := by
  have idx := cost_idxIR4 (bX := bX4) (pL := logWord) t
  have sd : Lvm.X.cost sd6 t ≤ 20 := by simp [sd6, Lvm.X.cost, blkSteps]
  have n : count right ≤ 823 := by
    unfold count; rw [chainOKLeaf4.2.1, chainOKPure4.2.1]; split <;> decide
  have read (lv ht lb : Nat) (h : ht ≤ 22) (l : lb ≤ 784) :
      Lvm.X.cost (read4IR bX4 logWord (cap right lv) (wB4 lv) ht lb) t ≤ 2^38 + 2^37 := by
    have h1 := cost_read4IR bX4 logWord (cap right lv) (wB4 lv) ht lb t (by omega) (by omega)
    have h2 := cost_cr4Pos bX4 logWord (cap right lv) ((ht-6)/2) lb (lb/8) t (by omega) (by omega)
    refine h1.trans ((Nat.add_le_add_left (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h)
      (show _ ≤ 80000 by omega)) 20).trans (by decide))
  have r0 := read 0 22 (if right then 768 else 784) (by decide) (by split <;> decide)
  have r1 := read 1 20 512 (by decide) (by decide)
  have f := fill_cost right t
  simp only [front, Lvm.X.cost, cost_chainIR, table_length]
  omega

end Packed674.JointInner.Front
