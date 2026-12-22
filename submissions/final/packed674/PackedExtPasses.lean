import PackedExtShift

-- Adapted from #901 CombinedCert by ext_transform.py.
namespace Lvm6.Balanced.Basis
open LeanVM.Parameters Lvm6.Subfield32.Whir
set_option autoImplicit false
set_option maxHeartbeats 450000

/-- The subfield basis changes the initial row. Each later step uses
the same vanishing-polynomial recurrence as the reference table. -/
def subfieldRow (n : Nat) : Nat → List K
  | 0 => (List.range n).map basisVec
  | i+1 => QC.wStep i (subfieldRow n i)

theorem subfieldRow_length (n : Nat) : ∀ i, (subfieldRow n i).length = n
  | 0 => by simp [subfieldRow]
  | i+1 => by simp [subfieldRow,QC.wStep,subfieldRow_length n i]

theorem subfieldRow_getD (n : Nat) : ∀ i, i ≤ n → ∀ j < n,
    (subfieldRow n i).getD j 0 = vanishingAt i (basisVec j)
  | 0, _, j, hj => by
    rw [subfieldRow,QC.getD_map_lt _ _ 0 _ (by simpa using hj),
      ← eval_vanishing,vanishing_zero,Polynomial.eval_X]
    simp [List.getD_eq_getElem?_getD,hj]
  | i+1, hi, j, hj => by
    rw [subfieldRow,QC.wStep,QC.getD_map_lt _ _ 0 _ (by rw [subfieldRow_length]; exact hj),
      QC.wMul,subfieldRow_getD n i (by omega) j hj,subfieldRow_getD n i (by omega) i (by omega),
      vanishingAt_succ]
    ring

/-- Advance both the values on the basis vectors and the coefficients of
the sparse polynomial. Each step reads the preceding rows only once. -/
def factorRows (n : Nat) : Nat → List K × List K
  | 0 => (subfieldRow n 0, (List.range n).map fun d => if d = 0 then 1 else 0)
  | v+1 =>
    let rows := factorRows n v
    let r := rows.1.getD v 0
    (QC.wStep v rows.1, (List.range n).map fun d =>
      rows.2.getD d 0 * r + if d = 0 then 0 else (rows.2.getD (d-1) 0)^2)

theorem factorRows_spec (n v : Nat) (hv : v ≤ n) :
    (factorRows n v).1 = subfieldRow n v ∧
    ∀ d < n, (factorRows n v).2.getD d 0 = weight v d := by
  induction v with
  | zero =>
    refine ⟨rfl,fun d hd => ?_⟩
    simp [factorRows,weight,List.getD_eq_getElem?_getD,hd]
  | succ v ih =>
    obtain ⟨hr,hc⟩ := ih (by omega)
    rw [factorRows]
    dsimp only
    rw [hr,subfieldRow_getD n v (by omega) v (by omega)]
    refine ⟨rfl,fun d hd => ?_⟩
    rw [QC.getD_map_lt _ _ 0 _ (by simpa using hd),
      show (List.range n).getD d 0 = d by simp [List.getD_eq_getElem?_getD,hd],
      hc d hd,hc (d-1) (by omega),weight,root]

/-- At most 17 entries per row for all passes used by the extractor. -/
def fastFactor (v d : Nat) : K :=
  let rows := factorRows (max v d + 1) v
  rows.2.getD d 0 * (rows.1.getD v 0)⁻¹

theorem fastFactor_eq (v d : Nat) : fastFactor v d = factor v d := by
  obtain ⟨hr,hc⟩ := factorRows_spec (max v d + 1) v (by omega)
  unfold fastFactor
  dsimp only
  rw [hr,hc d (by omega),subfieldRow_getD _ v (by omega) v (by omega),factor,root]

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters BinaryField
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000


/-- The first pass copies the low half into an empty window. Subsequent
passes add the high half shifted by each power of two in the sparse basis. -/
def passes (v : Nat) : Nat → XIR
  | 0 => shiftRun 0 0 (2*2^v) 1
  | n+1 => .seq (passes v n) (shiftRun (2*2^v) (2*2^n) (2*2^v) (fastFactor v n))

theorem passes_static (v n : Nat) (hv : v < 17) :
    WF (passes v n) ∧ NoLoopT (passes v n) ∧ hasOut (passes v n) = false ∧
    sizeIR (passes v n) = 54+55*n ∧
    (∀ t, cost (passes v n) t = 18+35*(2*2^v)+n*(19+35*(2*2^v))) ∧
    ∀ z, 193 < z → ¬ Writes (passes v n) z := by
  have hb : 2*2^v < 2^64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hv.le
    omega
  induction n with
  | zero =>
    simpa [passes] using shiftRun_static 0 0 (2*2^v) 1 hb
  | succ n ih =>
    obtain ⟨hw,hl,ho,hz,hc,hf⟩ := ih
    obtain ⟨aw,al,ao,az,ac,af⟩ := shiftRun_static (2*2^v) (2*2^n) (2*2^v) (fastFactor v n) hb
    refine ⟨⟨hw,aw⟩,⟨hl,al⟩,?_,?_,?_,fun z hz => not_or.mpr ⟨hf z hz,af z hz⟩⟩
    · simp [passes,hasOut,ho,ao]
    · rw [passes,sizeIR,hz,az]; omega
    · intro t; rw [passes,cost,hc,ac,Nat.succ_mul n]; omega

structure BlockState (M : Mem) (p q v : Nat) (lo hi : Nat → E2) (n : Nat) (s : St) : Prop where
  inv : Inv s.M
  state : MergeState s.M q v lo hi n
  keep : ∀ z, 193 < z → (z < q ∨ q+2*2^(v+1) ≤ z) → rd s.M z = rd M z

theorem block_init (v : Nat) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {p q : Nat} (hp : rd s.M 195 = toWord p) (hq : rd s.M 196 = toWord q)
    (win : Windows p q (2*2^(v+1))) (lo hi : Nat → E2)
    (read : ∀ i < 2^v, rdE2 s.M (p+2*i) = lo i)
    (empty : ∀ i < 2*2^(v+1), rd s.M (q+i) = 0) :
    BlockState s.M p q v lo hi 0 (semXIR I (passes v 0) s) := by
  obtain ⟨hl,hr,bp,bq,sep⟩ := win
  have pow : 2^(v+1) = 2^v*2 := pow_succ _ _
  have rg : 193 < regs := by decide
  have h := shiftRun_sem 0 0 (2*2^v) 1 I s hs hz hp hq
    ⟨hl,hr,by omega,by omega,by omega⟩
  let t := semXIR I (passes v 0) s
  have cell (i : Nat) (hi' : i < 2*2^v) : rdK t.M (q+i) = rdK s.M (p+i) := by
    refine (h.out i hi').trans ?_
    simp only [Nat.add_zero,mul_one]
    rw [Lvm.X.rdK,empty i (by omega)]
    exact zero_add _
  refine ⟨h.inv,MergeState.zero ?_,fun z he ho => h.keep z he (by omega)⟩
  intro i hi'
  split
  · rw [← read i (by omega)]
    unfold Lvm6.X.rdE2
    rw [Nat.add_assoc q,Nat.add_assoc p,cell _ (by omega),cell _ (by omega)]
  · unfold Lvm6.X.rdE2 Lvm.X.rdK
    rw [passes,Nat.add_assoc q,h.keep _ (by omega) (.inr (by omega)),h.keep _ (by omega) (.inr (by omega)),
      empty _ (by omega),empty _ (by omega)]
    rfl

theorem passes_sem (v : Nat) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {p q : Nat} (hp : rd s.M 195 = toWord p) (hq : rd s.M 196 = toWord q)
    (win : Windows p q (2*2^(v+1))) (lo hi : Nat → E2)
    (read : ∀ i < 2^v, rdE2 s.M (p+2*i) = lo i)
    (upper : ∀ i < 2^v, rdE2 s.M (p+2*2^v+2*i) = hi i)
    (empty : ∀ i < 2*2^(v+1), rd s.M (q+i) = 0) (n : Nat) (hn : n ≤ v+1) :
    BlockState s.M p q v lo hi n (semXIR I (passes v n) s) := by
  induction n with
  | zero => exact block_init v I s hs hz hp hq win lo hi read empty
  | succ n ih =>
    let u := semXIR I (passes v n) s
    have h := ih (by omega)
    obtain ⟨hl,hr,bp,bq,sep⟩ := win
    have pow : 2^(v+1) = 2^v*2 := pow_succ _ _
    have rg : 196 < regs := by decide
    have off := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ v by omega)
    have size : u.M.size = s.M.size := size_sem ..
    have shift := shiftRun_sem (2*2^v) (2*2^n) (2*2^v) (factor v n) I u h.inv (size.symm ▸ hz)
      ((h.keep 195 (by decide) (.inl (by omega))).trans hp)
      ((h.keep 196 (by decide) (.inl (by omega))).trans hq)
      ⟨by omega,by omega,by omega,by omega,by omega⟩
    rw [passes,semXIR_seq,fastFactor_eq]
    refine ⟨shift.inv,h.state.step (src := p) ?_ ⟨shift.out,fun z he _ ho => shift.keep z (by omega) ho⟩,?_⟩
    · intro i hi'
      rw [← upper i hi']
      unfold Lvm6.X.rdE2 Lvm.X.rdK
      rw [h.keep _ (by omega) (by omega),h.keep _ (by omega) (by omega)]
    · intro z he ho
      exact (shift.keep z he (by omega)).trans (h.keep z he ho)
end Lvm6.Balanced.Basis
