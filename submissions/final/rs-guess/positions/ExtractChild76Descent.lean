import ExtractChild76Num
import ExtractChild76Expand

namespace Packed674.ExtractChild76
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
open Lvm6.Inner4Ary.XDesc
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Phases
  Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel
  Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Out
  Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Q (decode6)
open Lvm6.BipBridge (notStateHit_of_notFullBad)
open scoped ENNReal

open _root_.Trial.Ladder (initial lastStd)

theorem descent_sem {I : Array Word} {L : Log} {h : List Ev}
    {cap0 cap1 : ByteArray} {w : WtE.Wt (0 + 7)} {σ : E2}
    {rs0 : List (Rnd E2)} {o0 : TailOut2 E2 14 31 (2 ^ 22)} {rs1 : List (Rnd E2)} {sc : List E2}
    (hcm : commits h = [(22, 97, word4Of L cap0 22 776),
                        (20, 128, word4Of L cap1 20 1024)])
    (hw0 : initial.WOK w)
    (hG0 : GoodRs initial.L.dom (fun t => (initial.par t).A) initial.L.d 7
      initial.t₀ rs0 (initial.word ((commits h).take 1)) (WtE.den w) σ)
    (htf0 : TailFacts2 initial.L
      (foldsQ initial.L.dom 7 rs0 (initial.word ((commits h).take 1)))
      (lastStd.word ((commits h).take 2))
      (WtE.den (wFolds WtE 7 rs0 w)) (foldsC 7 rs0 σ)
      (aOut (fun t => (initial.par t).A) (373500 - 7) initial.t₀ 7)
      initial.A' o0)
    (hG1 : GoodRs lastStd.Fv.dom (fun t => (lastStd.par t).A) lastStd.Fv.d 6 lastStd.t₀ rs1
      (lastStd.word ((commits h).take 2))
      (WtE.den (initial.wGlue (wFolds WtE 7 rs0 w) o0))
      (gluedCSum (foldsC 7 rs0 σ) o0.y o0.y' o0.lam o0.cSum))
    (hA1 : aOut (fun t => (lastStd.par t).A) initial.A' lastStd.t₀ 6 ≤
      (agree lastStd.Fv.dom (lastStd.Fv.fpoly sc)
        (foldsQ lastStd.Fv.dom 6 rs1 (lastStd.word ((commits h).take 2)))).card)
    (hC1 : lastStd.WOK (initial.wGlue (wFolds WtE 7 rs0 w) o0) →
      WtE.den (wFolds WtE 6 rs1 (initial.wGlue (wFolds WtE 7 rs0 w) o0))
        (lastStd.Fv.fpoly sc) =
      foldsC 6 rs1 (gluedCSum (foldsC 7 rs0 σ) o0.y o0.y' o0.lam o0.cSum))
    (sf : St) (hMf : Inv sf.M) (hOf : sf.o = #[]) (hszf : 2 ^ 36 ≤ sf.M.size)
    (hr0 : ∀ p < 2 ^ 22, ∀ t < (97),
      rdK sf.M (rows + (97) * p + t) =
        (word4Of L cap0 22 776 p).getD t 0)
    (hr1 : ∀ p < 2 ^ 20, ∀ t < 128,
      rdK sf.M (wB4 1 + 128 * p + t) = (word4Of L cap1 20 1024 p).getD t 0)
    (hch0 : ∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.ch 0 k) = (rs0.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 0 k + 2) = (rs0.getD k default).β)
    (hhi0 : ∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.hi 0 + 2 * k) = o0.hi.getD k 0)
    (hch1 : ∀ k < 6, Lvm6.X.rdE2 sf.M (FDep4.ch 1 k) = (rs1.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 1 k + 2) = (rs1.getD k default).β)
    (hsc1 : ∀ k < 518, Lvm6.X.rdE2 sf.M (FDep4.s + 2 * k) = sc.getD k 0) :
    let sl0 := semXIR I descent sf
    ∃ U0 : Tup E2 (0 + 7),
      DegLE (2 ^ 15 - 1 + 7) U0 ∧
      373500 - 7 ≤ (agree (domE 22 (by norm_num)) U0
        (word4K Trial.Ladder.lane 0 (0 + 7) 22 (commits h))).card ∧
      WtE.den w U0 = σ ∧
      Inv sl0.M ∧ sl0.o = #[] ∧ sl0.M.size = sf.M.size ∧
      ∀ m < 128, ∀ r < 32768,
        rd sl0.M (columns + str4 0 * (2 * m) + r) = (Packed674.ExtractChild76.dec4 U0 (m * 32768 + r)).toBitVec := by
  intro sl0
  have hw1 : lastStd.WOK (initial.wGlue (wFolds WtE 7 rs0 w) o0) :=
    hglue_E2Std_2L (by norm_num) w hw0 rs0 o0
  obtain ⟨n1_1, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14⟩ := num4_1
  obtain ⟨n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11⟩ := num4_0
  -- Level 1 (`fin_step4`)
  have hW1 : HoldsW sf.M (wB4 1) 20 (0 + 6) (lastStd.word ((commits h).take (lastStd.i + 1))) := by
    rw [hcm]; exact holdsW_rows4_1 hr1 _
  have hsc0 : SclOK sf.M FDep4.s (2 ^ 9 + 6) sc := fun k hk => hsc1 k (lt_of_lt_of_le hk (by decide))
  obtain ⟨st1, st2, st3, st4⟩ := startIR_cols I sf hMf (κ := 9) (ℓ := 6) (sA := FDep4.s) (colB := columns1)
    (str := str4 1) (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide : columns1 + 2 * str4 1 ≤ 2 ^ 36) hszf) (Or.inr (by decide)) hsc0
  generalize hs1a_eq : semXIR I (startIR 9 6 FDep4.s (columns1) (str4 1)) sf = s1a at st1 st2 st3 st4
  have hsz1a : 2 ^ 36 ≤ s1a.M.size := by rw [← hs1a_eq, size_sem]; exact hszf
  have hW1a : HoldsW s1a.M (buffer1 0) 20 (0 + 6) (lastStd.word ((commits h).take (lastStd.i + 1))) := by
    rw [n1_14]; exact hW1.of_frame fun x hx1 hx2 => st2 x (le_trans (by decide : regs ≤ wB4 1) hx1)
      (Or.inl (lt_of_lt_of_le hx2 (by decide : wB4 1 + 2 * (2 ^ 20 * 2 ^ (0 + 6)) ≤ columns1)))
  have hch1a : ∀ k < 6, Lvm6.X.rdE2 s1a.M (FDep4.ch 1 k) = ((rs1.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
      Lvm6.X.rdE2 s1a.M (FDep4.ch 1 k + 2) = ((rs1.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2 := fun k hk => by
    have hb := (fdep4_bounds 1 k (by decide) (Nat.lt_trans hk (by decide))).1
    have hmap : ((rs1.map fun r ↦ (r.α, r.β)).getD k (0, 0)) = ((rs1.getD k default).α, (rs1.getD k default).β) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases rs1[k]? <;> rfl
    have e0 := st2 _ (hb 0 (by decide)).1 (Or.inl (hb 0 (by decide)).2.2)
    have e1 := st2 _ (hb 1 (by decide)).1 (Or.inl (hb 1 (by decide)).2.2)
    have e2 := st2 _ (hb 2 (by decide)).1 (Or.inl (hb 2 (by decide)).2.2)
    have e3 := st2 _ (hb 3 (by decide)).1 (Or.inl (hb 3 (by decide)).2.2)
    rw [Nat.add_zero] at e0
    have h21 : FDep4.ch 1 k + 2 + 1 = FDep4.ch 1 k + 3 := rfl
    rw [hmap, rdE2_of_frame e0 e1, rdE2_of_frame e2 (h21 ▸ e3)]
    exact hch1 k hk
  obtain ⟨t1a, t1b, t1c, t1d, t1e, t1f⟩ := trIR_sem I (h := 20) (by decide) (m := 0) (j := 6)
    (rs1.map fun r ↦ (r.α, r.β)) _ s1a st3 (by norm_num)
    (fun k hk => ⟨(n1_4 k hk).1, lt_of_le_of_lt (n1_4 k hk).2.1 (by norm_num), (n1_4 k hk).2.1.trans hsz1a⟩)
    (fun k hk => ⟨(fdep4_bounds 1 k (by decide) (Nat.lt_trans hk (by decide))).1 0 (by decide) |>.1,
      (fdep4_bounds 1 k (by decide) (Nat.lt_trans hk (by decide))).2.1⟩) n1_5
    (fun k hk k' _ hk' => Or.inl (le_trans (fdep4_bounds 1 k (by decide) (Nat.lt_trans hk (by decide))).2.2.1 (n1_4 k' hk').2.2))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide : tables1 + 12 ≤ 2 ^ 36) hsz1a) (le_trans (by decide : (tables1 + 16) + 12 ≤ 2 ^ 36) hsz1a)
    n1_7 hW1a hch1a
  have hLv1 : LvRun4 I 20 (last) sf (517) (tables1) ((tables1 + 16)) 0 6 (nc4 1) 128 cutoff
      (domE 20 (by norm_num)) rs1 (lastStd.word ((commits h).take (lastStd.i + 1))) (fun _ x ↦ sc.getD x 0) := by
    have hchEq1 : (fun k => FDep4.ch 1 k + 0) = FDep4.ch 1 := funext fun _ => Nat.add_zero _
    have htr1 : semXIR I (last).tr sf =
        semXIR I (trIR 20 0 6 (buffer1) (FDep4.ch 1) (tables1) ((tables1 + 16))) s1a := by
      change semXIR I (trF 9 6 FDep4.s (columns1) (str4 1) 20 (buffer1) (FDep4.ch 1) (tables1) ((tables1 + 16))) sf = _
      rw [trF, semXIR_seq, hs1a_eq]
    rw [hchEq1, ← htr1] at t1a t1b t1c t1d t1f
    refine lvRun4_post I 20 (last) sf s1a (by decide)
      (Out := fun x => (∀ k, 1 ≤ k → k ≤ 6 → x < buffer1 k ∨ buffer1 k + bsz 20 0 6 k ≤ x) ∧
        (x < tables1 ∨ tables1 + 12 ≤ x) ∧ (x < (tables1 + 16) ∨ (tables1 + 16) + 12 ≤ x))
      st4 (fun u i' x hx => st1 u i' x (lt_of_lt_of_le hx (by decide)))
      (fun x hx hlo => st2 x hx (Or.inl (lt_of_lt_of_le hlo (by decide : cutoff ≤ columns1))))
      t1a t1b t1c t1d (fun x hx ho => t1f x hx ho.1 ho.2.1 ho.2.2)
      (fun x hx1 _ => ⟨fun k hk1 hk2 => Or.inr (le_trans (n1_6 k hk2 hk1).2 hx1),
        Or.inr (le_trans (by decide : tables1 + 12 ≤ columns1) hx1),
        Or.inr (le_trans (by decide : (tables1 + 16) + 12 ≤ columns1) hx1)⟩) (by decide)
      (fun x hx => ⟨fun k hk1 hk2 => Or.inl (lt_of_lt_of_le hx (n1_6 k hk2 hk1).1),
        Or.inl (lt_of_lt_of_le hx n1_8), Or.inl (lt_of_lt_of_le hx (by decide : cutoff ≤ (tables1 + 16)))⟩)
      (fun k hk => lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (n1_4 k hk).2.1) (by norm_num))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) n1_12 (by decide) (by decide) (by decide) n1_11
      (fun hL => groups1 _ (by rw [show (semXIR I (last).tr sf).M.size = sf.M.size from size_sem ..]; exact hszf) t1b hL)
      n1_1 n1_2
  obtain ⟨U1, hU1, hA1', hW1', ⟨Tc1, hRc1, hCc1⟩, hI1, hO1, hF1⟩ :=
    fin_step4 I (last) sf lastStd fin4_par_facts.1 fin4_par_facts.2.1 fin4_par_facts.2.2
      (fun _ => rfl) _ _ (commits h) hw1 rs1 sc hG1 hA1 hC1
      ⟨tables1, (tables1 + 16), nc4 1, _, rep_fpoly (κ := 9) (ℓ := 6) (by norm_num) (by norm_num) sc, hLv1⟩
  generalize hsl1_eq : semXIR I (levelX4 20 (last)) sf = sl1 at hCc1 hI1 hO1 hF1
  have hszL1 : 2 ^ 36 ≤ sl1.M.size := by rw [← hsl1_eq, size_sem]; exact hszf
  -- Level 0 (`mid_step4`): `glueIR 9 6 7 ; expand ; trIR 22 0 7`
  have hhi0' : SclOK sl1.M (FDep4.hi 0) 7 o0.hi := fun k hk => by
    have hb := fdep4_hi_bounds k hk
    rw [rdE2_of_frame (hF1 _ hb.1 hb.2.1) (hF1 _ hb.2.2.1 hb.2.2.2)]; exact hhi0 k hk
  obtain ⟨g1, g2, g3, g4⟩ := glueIR_cols I sl1 hI1 (κ' := 9) (ℓ' := 6) (ℓ := 7) (colB' := columns1) (str' := str4 1)
    (hA := FDep4.hi 0) (colB := columns) (str := str4 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide : columns + 2 * str4 0 ≤ 2 ^ 36) hszL1)
    (Or.inr (by decide)) (Or.inr (by decide))
    (fun u i' x hx => hCc1 u i' (lt_of_lt_of_le (Nat.add_lt_add_left i'.isLt _) (by have := bitsToNat_lt u; exact Nat.add_le_of_le_sub (by decide) (by have h := Nat.mul_le_mul_left 2 (Nat.le_sub_one_of_lt this); exact le_trans h (by decide)))) x (lt_of_lt_of_le hx (by decide))) hhi0'
  generalize hs0a_eq : semXIR I (glueIR 9 6 7 (columns1) (str4 1) (FDep4.hi 0) (columns) (str4 0)) sl1 = s0a at g1 g2 g3 g4
  have hsz0a : 2 ^ 36 ≤ s0a.M.size := by rw [← hs0a_eq, size_sem]; exact hszL1

  have read : ∀ p < 2 ^ 22, ∀ t < 97, rdK s0a.M (rows + 97 * p + t) =
      (word4Of L cap0 22 776 p).getD t 0 := by
    intro p hp t ht
    have low : regs ≤ rows + 97 * p + t :=
      le_trans (by decide : regs ≤ rows) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have high : rows + 97 * p + t < cutoff := by
      clear * - hp ht
      change 700000000 + 97 * p + t < 1200000000
      omega
    unfold rdK
    rw [g2 _ low (Or.inl (lt_of_lt_of_le high (by decide : cutoff ≤ columns))), hF1 _ low high]
    exact hr0 p hp t ht
  have hW0_and_exp := expand_sem I s0a g3 hsz0a (word4Of L cap0 22 776) read
    (20, 128, word4Of L cap1 20 1024)
  rw [← hcm] at hW0_and_exp
  obtain ⟨eb1, eb2, eb3, hW0b, eb5⟩ := hW0_and_exp
  generalize hs0b_eq : semXIR I expand s0a = s0b at eb1 eb2 eb3 hW0b eb5
  have hsz0b : 2 ^ 36 ≤ s0b.M.size := by rw [eb3]; exact hsz0a
  have hch0b : ∀ k < 7, Lvm6.X.rdE2 s0b.M (FDep4.ch 0 k) = ((rs0.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
      Lvm6.X.rdE2 s0b.M (FDep4.ch 0 k + 2) = ((rs0.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2 := fun k hk => by
    have hb := (fdep4_bounds 0 k (by decide) (Nat.lt_trans hk (by decide))).1
    have hmap : ((rs0.map fun r ↦ (r.α, r.β)).getD k (0, 0)) = ((rs0.getD k default).α, (rs0.getD k default).β) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases rs0[k]? <;> rfl
    have hcell : ∀ y, regs ≤ y → y < cutoff → rd s0b.M y = rd sf.M y := fun y hy1 hy2 => by
      rw [eb5 y hy1 (Or.inl (lt_of_lt_of_le hy2 (by decide : cutoff ≤ buffer 0))),
        g2 y hy1 (Or.inl (lt_of_lt_of_le hy2 (by decide : cutoff ≤ columns))), hF1 y hy1 hy2]
    have e0 := hcell _ (hb 0 (by decide)).1 (hb 0 (by decide)).2.1
    have e1 := hcell _ (hb 1 (by decide)).1 (hb 1 (by decide)).2.1
    have e2 := hcell _ (hb 2 (by decide)).1 (hb 2 (by decide)).2.1
    have e3 := hcell _ (hb 3 (by decide)).1 (hb 3 (by decide)).2.1
    rw [Nat.add_zero] at e0
    have h21 : FDep4.ch 0 k + 2 + 1 = FDep4.ch 0 k + 3 := rfl
    rw [hmap, rdE2_of_frame e0 e1, rdE2_of_frame e2 (h21 ▸ e3)]
    exact hch0 k hk
  obtain ⟨t0a, t0b, t0c, t0d, t0e, t0f⟩ := trIR_sem I (h := 22) (by decide) (m := 0) (j := 7)
    (rs0.map fun r ↦ (r.α, r.β)) (initial.word ((commits h).take (initial.i + 1))) s0b eb1 (by norm_num)
    (fun k hk => ⟨(n0_4 k hk).1, lt_of_le_of_lt (n0_4 k hk).2.1 (by norm_num), (n0_4 k hk).2.1.trans hsz0b⟩)
    (fun k hk => ⟨(fdep4_bounds 0 k (by decide) (Nat.lt_trans hk (by decide))).1 0 (by decide) |>.1, (fdep4_bounds 0 k (by decide) (Nat.lt_trans hk (by decide))).2.1⟩) n0_5
    (fun k hk k' _ hk' => Or.inl (le_trans (fdep4_bounds 0 k (by decide) (Nat.lt_trans hk (by decide))).2.2.2
      (le_trans (by decide : cutoff ≤ columns1 + str4 1 * 128) (n0_4 k' hk').2.2.1)))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide : tables + 14 ≤ 2 ^ 36) hsz0b) (le_trans (by decide : (tables + 16) + 14 ≤ 2 ^ 36) hsz0b)
    n0_6 hW0b hch0b
  have hLv0 : LvRun4 I 22 (first) sl1 (32774) (tables) ((tables + 16)) 0 7 (nc4 0) 256 0
      (domE 22 (by norm_num)) rs0 (initial.word ((commits h).take (initial.i + 1))) (candC 15 Tc1 o0.hi) := by
    have hchEq0 : (fun k => FDep4.ch 0 k + 0) = FDep4.ch 0 := funext fun _ => Nat.add_zero _
    have htr0 : semXIR I (first).tr sl1 =
        semXIR I (trIR 22 0 7 (buffer) (FDep4.ch 0) (tables) ((tables + 16))) s0b := by
      change semXIR I (.seq (glueIR 9 6 7 (columns1) (str4 1) (FDep4.hi 0) (columns) (str4 0))
        (.seq expand (trIR 22 0 7 (buffer) (FDep4.ch 0) (tables) ((tables + 16))))) sl1 = _
      rw [semXIR_seq, hs0a_eq, semXIR_seq, hs0b_eq]
    rw [hchEq0, ← htr0] at t0a t0b t0c t0d t0f
    refine lvRun4_post I 22 (first) sl1 s0a (by decide)
      (Out := fun x => (∀ k ≤ 7, x < buffer k ∨ buffer k + bsz 22 0 7 k ≤ x) ∧
        (x < tables ∨ tables + 14 ≤ x) ∧ (x < (tables + 16) ∨ (tables + 16) + 14 ≤ x))
      g4 (fun u i' x hx => g1 u i' x (lt_of_lt_of_le hx (by decide)))
      (fun _ _ h0 => absurd h0 (Nat.not_lt_zero _))
      t0a t0b t0c (t0d.trans eb2) (fun x hx ho => (t0f x hx (fun k _ hk => ho.1 k hk) ho.2.1 ho.2.2).trans (eb5 x hx (ho.1 0 (Nat.zero_le 7))))
      (fun x hx1 _ => ⟨fun k hk => Or.inr (le_trans (n0_4 k hk).2.2.2 hx1),
        Or.inr (le_trans (by decide : tables + 14 ≤ columns) hx1),
        Or.inr (le_trans (by decide : (tables + 16) + 14 ≤ columns) hx1)⟩) (by decide)
      (fun _ h0 => absurd h0 (Nat.not_lt_zero _))
      (fun k hk => lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (n0_4 k hk).2.1) (by norm_num))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) n0_9 (by decide) (by decide) (by decide) (Nat.zero_le _)
      (fun hL => groups0 _ (by rw [show (semXIR I (first).tr sl1).M.size = sl1.M.size from size_sem ..]; exact hszL1) t0b hL)
      n0_1 n0_2
  have hrep0 : RepT (initial.L.d) (candC 15 Tc1 o0.hi) (initial.L.cand o0.hi U1) :=
    rep_cand (ko := 14) (ℓ := 7) (h := 22) (κ' := 9) (ℓ' := 6) (h' := 20) (kq := 6) (t := 31) (c := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hRc1 o0.hi
  obtain ⟨U0, hU0, hA0, hW0, ⟨Tc0, hRc0, hCc0⟩, hI0, hO0, -⟩ :=
    mid_step4 I (first) sl1 initial (.fin lastStd)
      (mid4_par_facts).1 (mid4_par_facts).2.1 (mid4_par_facts).2.2
      rfl rfl rfl (fun w hw rs hi => hWH_E (by norm_num) w hw rs hi)
      (fun w hw rs o => den_wGlueE2Std_2L 14 7 22 9 6 20 6 31 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (wFolds WtE 7 rs w) (by rw [wFolds_fst]; exact hw.1) o)
      (fun _ => rfl) w σ (commits h) hw0 rs0 o0 hG0 htf0 U1 hU1 hA1' hW1'
      ⟨tables, (tables + 16), nc4 0, candC 15 Tc1 o0.hi, hrep0, hLv0⟩
  have hsl0Eq : sl0 = semXIR I (levelX4 22 (first)) sl1 := by
    simp only [sl0, descent, semXIR_seq, hsl1_eq]
  rw [hsl0Eq]
  have hword0 : initial.word ((commits h).take (initial.i + 1)) =
      word4K Trial.Ladder.lane 0 (0 + 7) 22 (commits h) := by
    funext u p
    simp only [initial, mid4KStd, word4K, List.getElem?_take, show 0 < 0 + 1 by decide, ↓reduceIte]
  rw [hword0] at hA0
  refine ⟨U0, hU0, hA0, hW0, hI0, hO0.trans (hO1.trans hOf), (size_sem ..).trans (by rw [← hsl1_eq, size_sem]), ?_⟩
  intro m hm r hr
  let u : Fin (0 + 7) → Bool := fun k ↦ m.testBit k
  have hu : bitsToNat u = m := bitsToNat_testBit (κ := 0 + 7) (by clear * - hm; norm_num; omega)
  have e1 : (fun k : Fin (0 + 7) ↦ (m * 32768 + r).testBit (15 + k)) = u := funext fun k ↦ by
    have hdiv : (m * 32768 + r) / 2 ^ 15 = m := by clear * - hr; omega
    rw [show 15 + (k : ℕ) = k + 15 by omega, ← Nat.testBit_div_two_pow, hdiv]
  have e2 : bitsToNat (fun k : Fin 15 ↦ (m * 32768 + r).testBit k) = r := by
    have hmod : (m * 32768 + r) % 2 ^ 15 = r := by clear * - hr; omega
    have : (fun k : Fin 15 ↦ (m * 32768 + r).testBit k) = fun k : Fin 15 ↦ r.testBit k := funext fun k ↦ by
      have hk : (k : ℕ) < 15 := k.isLt
      have htb := Nat.testBit_mod_two_pow (m * 32768 + r) 15 k
      simp only [decide_eq_true hk, Bool.true_and, hmod] at htb
      exact htb.symm
    rw [this]; exact bitsToNat_testBit (κ := 15) (by clear * - hr; omega)
  have hStrLe : 32768 ≤ initial.L.d + 1 := by decide
  have hc := hCc0 u 0 (by rw [hu]; clear * - hm; omega) r (lt_of_lt_of_le hr hStrLe)
  dsimp only [first] at hc
  rw [hu, Fin.val_zero, Nat.add_zero, coord0_E2] at hc
  rw [dec4_of_rep hRc0, e1, e2]
  have hbf : wK (rd (semXIR I (levelX4 22 (first)) sl1).M (columns + str4 0 * (2 * m) + r)) = (Tc0 u r).re := hc
  rw [← hbf, wK, BF64.toBitVec_ofBitVec]

end Packed674.ExtractChild76
