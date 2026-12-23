import UnifiedAlignment
import UnifiedDescent
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000

namespace Packed674.Unified.Machine
open Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6 Lvm6.X Lvm6.Whir Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Whir4Ext
open LeanVM.Parameters LeanVM.Protocol.Whir
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal ENNReal

open private Lvm6.Inner4Ary.XSpec.roundsPT_run4 from Lvm6Inner4XSpec

/-- After eight folds the first tail has eight high coefficients and a commitment at index nine. -/
private theorem tailP2_4ary_hi_and_cap {M : MidLvS E2 WtE (2 ^ 22) 8 (2 ^ 20) 5}
    (hnh : M.L.nh = 8) (hko : M.L.ko = 13) (hkq : M.L.kq = 5) (_ht : M.L.t = 27)
    (hht : M.ht = 20) (hwd : M.wd = 64) (_hi : M.i = 0)
    {rs : List (Rnd E2)} {l : List Ev} {o : TailOut2 E2 M.L.ko M.L.t (2 ^ 22)}
    (h : (tailP2_4ary M.L chalE2T M.ht M.wd M.i M.TQ M.TLam (M.vals rs)).after l = some (.ret o)) :
    l.length = 50 ∧
    (∃ w, l[9]? = some (.commit 20 64 w)) ∧
    ∀ k < 8, ∃ x, l[k]? = some (.read x) ∧ o.hi.getD k 0 = e2OfE x := by
  unfold tailP2_4ary at h
  obtain ⟨hiV, l1, l2, rfl, ha1, hA⟩ := after_bind_ret h
  obtain ⟨_, l3, l4, rfl, ha3, hB⟩ := after_bind_ret hA
  obtain ⟨_, l5, l6, rfl, ha5, hC⟩ := after_bind_ret hB
  obtain ⟨zv, l7, l8, rfl, ha7, hD⟩ := after_bind_ret hC
  obtain ⟨y, l9, l10, rfl, ha9, hE⟩ := after_bind_ret hD
  obtain ⟨y', l11, l12, rfl, ha11, hF⟩ := after_bind_ret hE
  obtain ⟨qv, l13, l14, rfl, ha13, hG⟩ := after_bind_ret hF
  obtain ⟨lv, l15, l16, rfl, ha15, hH⟩ := after_bind_ret hG
  obtain ⟨rows, l17, l18, rfl, ha17, hI⟩ := after_bind_ret hH
  obtain ⟨rfl, hret⟩ := after_ret_eq hI
  have ho : o.hi = hiV := congrArg TailOut2.hi (VerifierProgram.ret.inj hret)
  obtain ⟨hl1, hhi⟩ := readFs_run 8 (hnh ▸ ha1)
  have hl3 : l3.length = 1 := by
    change (VerifierProgram.sampleChallenge >>= fun _ => VerifierProgram.ret ()).after l3 = some (.ret _) at ha3
    obtain ⟨_, ls, lr, rfl, hs, hr⟩ := after_bind_ret ha3
    obtain ⟨rfl, _⟩ := after_ret_eq hr
    unfold VerifierProgram.sampleChallenge at hs
    cases ls with
    | nil => simp [VerifierProgram.after] at hs
    | cons e r =>
      cases e <;> simp [VerifierProgram.after] at hs
      obtain ⟨rfl, _⟩ := after_ret_eq hs; rfl
  have h5 : ∃ w, l5 = [.commit 20 64 w] := by
    rw [hht, hwd] at ha5
    unfold VerifierProgram.readCommitment at ha5
    cases l5 with
    | nil => simp [VerifierProgram.after] at ha5
    | cons e r =>
      cases e <;> simp [VerifierProgram.after] at ha5
      rename_i ht' wd' w
      obtain ⟨⟨rfl, rfl⟩, ha5'⟩ := ha5
      obtain ⟨rfl, _⟩ := after_ret_eq ha5'
      exact ⟨w, rfl⟩
  obtain ⟨w, rfl⟩ := h5
  have hl7 : l7.length = 28 := by
    rw [hko, draws4E2_eq_drawN] at ha7
    obtain ⟨cs, l7', hcs, rfl, ha7'⟩ := drawN_run 28 l7 ha7
    obtain ⟨rfl, _⟩ := after_ret_eq ha7'
    simp [hcs]
  obtain ⟨_, rfl, -⟩ := readF_run ha9
  obtain ⟨_, rfl, -⟩ := readF_run ha11
  obtain ⟨_, _, cs13, rfl, hcs13, -⟩ := grpT_run (hkq ▸ ha13)
  obtain ⟨_, _, cs15, rfl, hcs15, -⟩ := grpT_run ha15
  have hl17 : l17.length = 1 := by
    unfold VerifierProgram.queryOpenings at ha17
    cases l17 with
    | nil => simp [VerifierProgram.after] at ha17
    | cons e r =>
      cases e <;> simp [VerifierProgram.after] at ha17
      obtain ⟨rfl, _⟩ := after_ret_eq ha17; rfl
  refine ⟨by simp [hl1, hl3, hl7, hcs13, hcs15, hl17], ⟨w, ?_⟩, fun k hk => ?_⟩
  · rw [List.getElem?_append_right (by omega), hl1, show 9 - 8 = 1 by decide,
      List.getElem?_append_right (by omega), hl3, show 1 - 1 = 0 by decide,
      List.getElem?_append_left (by simp)]; rfl
  · obtain ⟨x, hxk, hxv⟩ := hhi k hk
    exact ⟨x, by rw [List.getElem?_append_left (by omega)]; exact hxk, by rw [ho]; exact hxv⟩

theorem opening_segment {M : MidLvS E2 WtE (2 ^ 22) 8 (2 ^ 20) 5}
    {cl : StackClaim6} {h : List Ev} {N₀ : ℕ}
    (hnh : M.L.nh = 8) (hko : M.L.ko = 13) (hkq : M.L.kq = 5) (ht : M.L.t = 27)
    (hht : M.ht = 20) (hwd : M.wd = 64) (hi : M.i = 0)
    (hO : OpenSem4 M finLeaf4Std (Packed674.Unified.w₀4 cl) cl.2 (265000 - 8) (commits h) (h.drop N₀)) :
    ∃ (rs0 : List (Rnd E2)) (o0 : TailOut2 E2 M.L.ko M.L.t (2 ^ 22))
      (rs1 : List (Rnd E2)) (sc : List E2) (w1 : LeanVM.Protocol.Compile.Word),
      (h[N₀ + 65]? = some (.commit 20 64 w1)) ∧
      GoodRs M.L.dom (fun t => (M.par t).A) M.L.d 8 M.t₀ rs0 (M.word ((commits h).take (M.i + 1)))
        (WtE.den (Packed674.Unified.w₀4 cl)) cl.2 ∧
      TailFacts2 M.L
        (foldsQ M.L.dom 8 rs0 (M.word ((commits h).take (M.i + 1))))
        (finLeaf4Std.word ((commits h).take (M.i + 2)))
        (WtE.den (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl))) (foldsC 8 rs0 cl.2)
        (aOut (fun t => (M.par t).A) (265000 - 8) M.t₀ 8) M.A' o0 ∧
      GoodRs finLeaf4Std.Fv.dom (fun t => (finLeaf4Std.par t).A) finLeaf4Std.Fv.d 5 finLeaf4Std.t₀ rs1
        (finLeaf4Std.word ((commits h).take (finLeaf4Std.i + 1)))
        (WtE.den (M.wGlue (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl)) o0))
        (gluedCSum (foldsC 8 rs0 cl.2) o0.y o0.y' o0.lam o0.cSum) ∧
      aOut (fun t => (finLeaf4Std.par t).A) M.A' finLeaf4Std.t₀ 5 ≤
        (LeanVM.Protocol.Whir.AffineCombiner.agree finLeaf4Std.Fv.dom (finLeaf4Std.Fv.fpoly sc)
          (foldsQ finLeaf4Std.Fv.dom 5 rs1 (finLeaf4Std.word ((commits h).take (finLeaf4Std.i + 1))))).card ∧
      (finLeaf4Std.WOK (M.wGlue (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl)) o0) →
        WtE.den (wFolds WtE 5 rs1 (M.wGlue (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl)) o0))
          (finLeaf4Std.Fv.fpoly sc) =
        foldsC 5 rs1 (gluedCSum (foldsC 8 rs0 cl.2) o0.y o0.y' o0.lam o0.cSum)) ∧
      (∀ k < 8, ∃ c c' : E, h[N₀ + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 7 * k + 6]? = some (.sample c') ∧
        (rs0.getD k default).α = e2OfE c ∧ (rs0.getD k default).β = e2OfE c') ∧
      (∀ k < 8, ∃ x : E, h[N₀ + 56 + k]? = some (.read x) ∧ o0.hi.getD k 0 = e2OfE x) ∧
      (∀ k < 5, ∃ c c' : E, h[N₀ + 106 + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 106 + 7 * k + 6]? = some (.sample c') ∧
        (rs1.getD k default).α = e2OfE c ∧ (rs1.getD k default).β = e2OfE c') ∧
      (∀ k < 517, ∃ x : E, h[N₀ + 106 + 35 + k]? = some (.read x) ∧ sc.getD k 0 = e2OfE x) := by
  obtain ⟨rs0, l1, l2, e1, ha1, hG0, o0, l3, l4, e2, ha3, htf0, hfin⟩ := hO
  obtain ⟨rs1, l5, l6, e5, ha5, hG1, sc, l7, l8, e7, ha7, hA1, hC1⟩ := hfin
  obtain ⟨hl1, hrs0⟩ := Lvm6.Inner4Ary.XSpec.roundsPT_run4 8 ha1
  obtain ⟨hl3, ⟨w1, hcap1⟩, hhi0⟩ := tailP2_4ary_hi_and_cap hnh hko hkq ht hht hwd hi ha3
  obtain ⟨hl5, hrs1⟩ := Lvm6.Inner4Ary.XSpec.roundsPT_run4 5 ha5
  have hnf : finLeaf4Std.Fv.nf = 517 := rfl
  obtain ⟨_, hsc1⟩ := readFs_run 517 (hnf ▸ ha7)
  have hg : ∀ j, h[N₀ + j]? = (l1 ++ (l3 ++ (l5 ++ (l7 ++ l8))))[j]? := fun j => by
    rw [← e7, ← e5, ← e2, ← e1, List.getElem?_drop]
  refine ⟨rs0, o0, rs1, sc, w1, ?_, hG0, htf0, hG1, hA1, hC1, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [hg 65, List.getElem?_append_right (by omega), hl1, show 65 - 56 = 9 by decide,
      List.getElem?_append_left (by omega)]
    exact hcap1
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hrs0 k hk
    exact ⟨c, c', by rw [show N₀ + 7 * k + 5 = N₀ + (7 * k + 5) by omega, hg, List.getElem?_append_left (by omega)]; exact b1,
      by rw [show N₀ + 7 * k + 6 = N₀ + (7 * k + 6) by omega, hg, List.getElem?_append_left (by omega)]; exact b2, b3, b4⟩
  · obtain ⟨x, b1, b2⟩ := hhi0 k hk
    exact ⟨x, by rw [show N₀ + 56 + k = N₀ + (56 + k) by omega, hg, List.getElem?_append_right (by omega), hl1,
      show 56 + k - 56 = k by omega, List.getElem?_append_left (by omega)]; exact b1, b2⟩
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hrs1 k hk
    exact ⟨c, c',
      by rw [show N₀ + 106 + 7 * k + 5 = N₀ + (106 + 7 * k + 5) by omega, hg,
          List.getElem?_append_right (by omega), hl1, show 106 + 7 * k + 5 - 56 = 50 + 7 * k + 5 by omega,
          List.getElem?_append_right (by omega), hl3, show 50 + 7 * k + 5 - 50 = 7 * k + 5 by omega,
          List.getElem?_append_left (by omega)]; exact b1,
      by rw [show N₀ + 106 + 7 * k + 6 = N₀ + (106 + 7 * k + 6) by omega, hg,
          List.getElem?_append_right (by omega), hl1, show 106 + 7 * k + 6 - 56 = 50 + 7 * k + 6 by omega,
          List.getElem?_append_right (by omega), hl3, show 50 + 7 * k + 6 - 50 = 7 * k + 6 by omega,
          List.getElem?_append_left (by omega)]; exact b2, b3, b4⟩
  · obtain ⟨x, b1, b2⟩ := hsc1 k hk
    exact ⟨x,
      by rw [show N₀ + 106 + 35 + k = N₀ + (106 + 35 + k) by omega, hg,
          List.getElem?_append_right (by omega), hl1, show 106 + 35 + k - 56 = 50 + 35 + k by omega,
          List.getElem?_append_right (by omega), hl3, show 50 + 35 + k - 50 = 35 + k by omega,
          List.getElem?_append_right (by omega), hl5, show 35 + k - 35 = k by omega,
          List.getElem?_append_left (by omega)]; exact b1, b2⟩


/-- The correspondence the Fiat–Shamir reduction must supply for the
    very same final state returned by the log walk. -/
def History (π : Proof) (L : Log) (ns : NS4) (h : List Ev) : Prop :=
  List.Forall₂ (EvMatchesNV4 π) h ns.acc.reverse ∧
  (commits h).length = ns.caps.length ∧
  ∀ idx < ns.caps.length, ∃ co ht lv lb,
    ns.caps[idx]? = some (co, ht, lv, lb) ∧
    (commits h)[idx]? = some (ht, lb / 8, word4Of L (π.extract co (co + 2048)) ht lb)

theorem history_rows {π : Proof} {L : Log} {ns : NS4} {h : List Ev}
    (hcaps' : ns.caps = [(952,22,6,1552),(68992,20,6,512)])
    (hf : List.Forall₂ (NV4MatchesSrc4 query π L) ns.acc.reverse sources)
    (hhist : History π L ns h) :
    List.Forall₂ (EvSrc4 query π L) sources h ∧
    commits h = [(22,194,word4Of L (π.extract 952 3000) 22 1552),
                 (20,64,word4Of L (π.extract 68992 71040) 20 512)] := by
    obtain ⟨he,hComLen,hCapEq⟩ := hhist
    refine ⟨evSrc4_of_matches he hf, ?_⟩
    have hcl2 : (commits h).length = 2 := by rw [hComLen, hcaps']; rfl
    obtain ⟨co0, ht0, lv0, lb0, h0a, h0b⟩ := hCapEq 0 (by rw [hcaps']; decide)
    obtain ⟨co1, ht1, lv1, lb1, h1a, h1b⟩ := hCapEq 1 (by rw [hcaps']; decide)
    rw [hcaps'] at h0a h1a; simp at h0a h1a
    rcases h0a with ⟨rfl, rfl, rfl, rfl⟩; rcases h1a with ⟨rfl, rfl, rfl, rfl⟩
    cases hcm : commits h with
    | nil => simp [hcm] at hcl2
    | cons x0 rest =>
      cases rest with
      | nil => simp [hcm] at hcl2
      | cons x1 rest2 =>
        cases rest2 with
        | cons _ _ => simp [hcm] at hcl2
        | nil =>
          rw [hcm] at h0b h1b; simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h0b h1b
          rw [h0b, h1b]

theorem load_opening {c : Digest} {π : Proof} {L : Log} {h : List Ev} {cl : StackClaim6}
    (hs : π.size = proofSize)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (nh : ¬ StateHit L)
    (hfor : List.Forall₂ (EvSrc4 query π L) sources h)
    (ho : OpeningEvidence cl h)
    (s₀ : St) (hM₀ : Inv s₀.M) (hO₀ : s₀.o = #[]) (hsz₀ : logBase + L.length + L.length ≤ s₀.M.size) :
    let sf := semXIR (extractorInput c π L).toArray front s₀
    ∃ (rs0 : List (Rnd E2)) (o0 : TailOut2 E2 13 27 (2 ^ 22))
      (rs1 : List (Rnd E2)) (sc : List E2),
      GoodRs initial.L.dom (fun t => (initial.par t).A) initial.L.d 8 initial.t₀ rs0 (initial.word ((commits h).take (initial.i + 1)))
        (WtE.den (Packed674.Unified.w₀4 cl)) cl.2 ∧
      TailFacts2 initial.L
        (foldsQ initial.L.dom 8 rs0 (initial.word ((commits h).take (initial.i + 1))))
        (finLeaf4Std.word ((commits h).take (initial.i + 2)))
        (WtE.den (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl))) (foldsC 8 rs0 cl.2)
        (aOut (fun t => (initial.par t).A) (265000 - 8) initial.t₀ 8) initial.A' o0 ∧
      GoodRs finLeaf4Std.Fv.dom (fun t => (finLeaf4Std.par t).A) finLeaf4Std.Fv.d 5 finLeaf4Std.t₀ rs1
        (finLeaf4Std.word ((commits h).take (finLeaf4Std.i + 1)))
        (WtE.den (initial.wGlue (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl)) o0))
        (gluedCSum (foldsC 8 rs0 cl.2) o0.y o0.y' o0.lam o0.cSum) ∧
      aOut (fun t => (finLeaf4Std.par t).A) initial.A' finLeaf4Std.t₀ 5 ≤
        (LeanVM.Protocol.Whir.AffineCombiner.agree finLeaf4Std.Fv.dom (finLeaf4Std.Fv.fpoly sc)
          (foldsQ finLeaf4Std.Fv.dom 5 rs1 (finLeaf4Std.word ((commits h).take (finLeaf4Std.i + 1))))).card ∧
      (finLeaf4Std.WOK (initial.wGlue (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl)) o0) →
        WtE.den (wFolds WtE 5 rs1 (initial.wGlue (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl)) o0))
          (finLeaf4Std.Fv.fpoly sc) =
        foldsC 5 rs1 (gluedCSum (foldsC 8 rs0 cl.2) o0.y o0.y' o0.lam o0.cSum)) ∧
    Inv sf.M ∧ sf.o = #[] ∧ sf.M.size = s₀.M.size ∧
    (∀ p < 2 ^ 22, ∀ t < 194, rdK sf.M (rows + 194 * p + t) = (word4Of L (π.extract 952 3000) 22 1552 p).getD t 0) ∧
    (∀ p < 2 ^ 20, ∀ t < 64, rdK sf.M (wB4 1 + 64 * p + t) = (word4Of L (π.extract 68992 71040) 20 512 p).getD t 0) ∧
    (∀ k < 8, Lvm6.X.rdE2 sf.M (FDep4.ch 0 k) = (rs0.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 0 k + 2) = (rs0.getD k default).β) ∧
    (∀ k < 8, Lvm6.X.rdE2 sf.M (FDep4.hi 0 + 2 * k) = o0.hi.getD k 0) ∧
    (∀ k < 5, Lvm6.X.rdE2 sf.M (FDep4.ch 1 k) = (rs1.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 1 k + 2) = (rs1.getD k default).β) ∧
    (∀ k < 517, Lvm6.X.rdE2 sf.M (FDep4.s + 2 * k) = sc.getD k 0) := by
  obtain ⟨N₀,_,_,hop⟩ := ho
  obtain ⟨rs0,o0,rs1,sc,w1,hcap,g0,t0,g1,a1,c1,r0,hi,r1,fs⟩ :=
    opening_segment (M := initial) rfl rfl rfl rfl rfl rfl rfl hop
  refine ⟨rs0,o0,rs1,sc,g0,t0,g1,a1,c1,?_⟩
  exact
    front_sem (rs0 := rs0) (o0 := o0) (rs1 := rs1) (sc := sc) hs hq ht nh hfor hcap r0 hi r1 fs s₀ hM₀ hO₀ hsz₀

end Packed674.Unified.Machine
