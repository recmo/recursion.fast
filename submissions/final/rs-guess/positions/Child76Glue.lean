import Child76Cols

-- Specialization of the generic terminal phases in SparsePack014.
namespace Trial.Entry.Child76.Refine
open Packed674 Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)
def Tail2Public (ps : Array Nat) (M : Mem) {ko t n : ℕ} (oc : TailOut2C) (o : Lvm6.Whir.TailOut2 E2 ko t n) : Prop :=
  oc.hi.map (ev2 M) = o.hi ∧
  oc.z.map (ev2 M) = List.ofFn o.z ∧
  oc.z'.map (ev2 M) = List.ofFn o.z' ∧
  ev2 M oc.y = o.y ∧
  ev2 M oc.y' = o.y' ∧
  ps.toList = List.ofFn (fun k => (o.ps k : ℕ)) ∧
  ev2 M oc.lam = o.lam ∧
  o.cSum = ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * (oc.c.map (ev2 M)).getD k 0 ∧
  oc.c.length = t
theorem claimGluePublic {ps : Array Nat} {c : Ctx} {M : Mem} (σc : C2) (rc : List RndC)
    (rs : List (Lvm6.Whir.Rnd E2)) (oc : TailOut2C)
    {ko t n : ℕ} (o : Lvm6.Whir.TailOut2 E2 ko t n)
    (hr : RndsRep M rc rs) (hoc : Tail2Public ps M oc o) :
    HsA c M (claimGlue2G σc rc oc) fun s =>
      ev2 M s = Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC rs.length rs (ev2 M σc))
        o.y o.y' o.lam o.cSum := by
  obtain ⟨_, _, _, hy, hy', _, hlam, hcsum, hclen⟩ := hoc
  unfold claimGlue2G
  refine hsA_of_hs (hs_bind (hs_foldsCG rc σc) fun σf hσf =>
    hs_bind (hs_g2Zero σc) fun z hz =>
      hs_bind (hs_g2Mul oc.lam oc.y σf) fun acc1 hacc1 =>
        hs_bind (hs_g2Mul oc.lam oc.lam z) fun lam2 hlam2 =>
          hs_bind (hs_g2Mul lam2 oc.y' acc1) fun acc2 hacc2 =>
            hs_mono (hs_psumG hz oc.lam oc.c 1 lam2 acc2 (by
              rw [ev2_mul hlam2, Lvm6.QC.ev2_of_zero hz, add_zero, pow_two])) fun s hs => ?_)
  have hof : oc.c.map (ev2 M) = List.ofFn fun k : Fin t => (oc.c.map (ev2 M)).getD k 0 := by
    apply List.ext_getElem (by simp [hclen])
    intro k hk _
    simp only [List.getElem_ofFn]
    exact (List.getD_eq_getElem _ 0 hk).symm
  rw [hs, ev2_mul hacc2, ev2_mul hacc1, ev2_mul hlam2, Lvm6.QC.ev2_of_zero hz, add_zero,
    hσf rs hr, hof, psV_ofFn, hy, hy', hlam, hcsum, Lvm6.Whir.gluedCSum]
  have hsum : ∑ k : Fin t, o.lam ^ (1 + (k : ℕ) + 2) * (oc.c.map (ev2 M)).getD k 0 =
      ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * (oc.c.map (ev2 M)).getD k 0 :=
    Finset.sum_congr rfl fun k _ => by rw [show 1 + (k : ℕ) + 2 = (k : ℕ) + 3 by omega]
  rw [hsum]; ring

theorem gluePublic (ps : Array Nat) {ℓ : ℕ} (w : Lvm6.Whir.WtE.Wt (0 + ℓ)) (Pre : Mem → Prop)
    (wGp : List RndC → List C2 → Cell → BM C2)
    (hwok : Lvm6.Whir.wokE 15 ℓ w) (hwp : WAt Pre w wGp)
    (rcP : List RndC) (rs : List (Lvm6.Whir.Rnd E2))
    (oc : TailOut2C) (o : Lvm6.Whir.TailOut2 E2 14 31 (2 ^ 22))
    (wss : List (List C2)) (hlenP : rs.length = ℓ) :
    WAt (ℓ := 6) (fun M => Pre M ∧ RndsRep M rcP rs ∧ Tail2Public ps M oc o)
      (wGlueE2Std_2L 9 6 14 31 22 (Lvm6.Whir.wFolds Lvm6.Whir.WtE ℓ rs w) o)
      (Trial.glue ps wGp rcP oc wss) := by
  intro c M ⟨hP, hrP, hoc⟩ rc rs' hr' hl' τ hτ gate hgate
  obtain ⟨_, hzs, hzs', _, _, hps, hlam, _, _⟩ := hoc
  have hν : oc.z.length = 15 := by simpa using congrArg List.length hzs
  have hν' : oc.z'.length = 15 := by simpa using congrArg List.length hzs'
  have hY : (rc.map (·.α) ++ τ).map (ev2 M) = rs'.map (·.α) ++ τ.map (ev2 M) := by
    rw [List.map_append, rndsRep_alpha hr']
  have hyl : (rc.map (·.α) ++ τ).length = w.1 := by
    have hτ' : τ.length = 9 := hτ
    rw [List.length_append, List.length_map, List.Forall₂.length_eq hr', hl', hτ', hwok.1]
  unfold Trial.glue
  refine hsA_bind (hwp c M hP rcP rs hrP hlenP _ hyl gate hgate) fun pv hpv => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Zero oc.lam)) fun z hz => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Const 1 z)) fun one hone => ?_
  have hone' : ev2 M one = 1 := ev2_one' hone
  refine hsA_bind (hsA_prodFG hz hone' oc.z.length (eqFac z one oc.z)
    (fun i X => 1 + ((oc.z.map (ev2 M)).getD i 0 + X))
    (fun i x => hsA_of_hs (hs_eqFac hz hone' oc.z i x)) _) fun ev hev => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul oc.lam ev pv)) fun acc1 hacc1 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul oc.lam oc.lam z)) fun lam2 hlam2 => ?_
  refine hsA_bind (hsA_prodFG hz hone' oc.z'.length (eqFac z one oc.z')
    (fun i X => 1 + ((oc.z'.map (ev2 M)).getD i 0 + X))
    (fun i x => hsA_of_hs (hs_eqFac hz hone' oc.z' i x)) _) fun ev' hev' => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul lam2 ev' acc1)) fun acc2 hacc2 => ?_
  refine hsA_mono (publicCols_ok hz hone' oc.lam _ ps lam2 acc2 (by
    rw [ev2_mul hlam2, Lvm6.QC.ev2_of_zero hz, add_zero, pow_two])) fun r hr => ?_
  have hma : Lvm6.Whir.MA ((rs'.map (·.α)).length + 9)
      (wGlueE2Std_2L 9 6 14 31 22 (Lvm6.Whir.wFolds Lvm6.Whir.WtE ℓ rs w) o).2 := by
    rw [List.length_map, hl']
    exact (hglue_E2Std_2L (by norm_num) w hwok rs o).2
  rw [wFolds_snd 6 rs' _ hl', foldsT_MA _ _ 9 hma, hr, ev2_mul hacc2, ev2_mul hacc1, ev2_mul hlam2,
    Lvm6.QC.ev2_of_zero hz, add_zero, hev, hev', hpv, ← hY]
  rw [hps, colsV_ofFn, hν, hν', ← eqL_eq o.z _ hzs, ← eqL_eq o.z' _ hzs', hlam]
  have hsum : ∑ k : Fin 31, o.lam ^ (1 + (k : ℕ) + 2) *
        Lvm6.Whir.colL 15 (o.ps k) ((rc.map (·.α) ++ τ).map (ev2 M)) =
      ∑ k : Fin 31, o.lam ^ ((k : ℕ) + 3) *
        Lvm6.Whir.colL 15 (o.ps k) ((rc.map (·.α) ++ τ).map (ev2 M)) :=
    Finset.sum_congr rfl fun k _ => by rw [show 1 + (k : ℕ) + 2 = (k : ℕ) + 3 by omega]
  rw [hsum]
  show _ = _ + o.lam * _ + o.lam ^ 2 * _ + _
  ring

end Trial.Entry.Child76.Refine
