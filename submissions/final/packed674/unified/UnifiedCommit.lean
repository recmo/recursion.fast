import UnifiedCandidates

set_option autoImplicit false
namespace Packed674.Unified
open Lvm6
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.EndToEnd.Front
open Lvm.FS Lvm.E2V
open Lvm.Replay hiding bl
open Lvm6.TwoLevel hiding wGlueE2_2L den_wGlueE2_2L hglue_E2_2L
open Lvm6.Whir hiding εW
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2
open Polynomial Finset
open scoped NNReal ENNReal

open Lvm6.Inner4Ary.Whir4Ext (ε4 ε4_lt_one)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Two independent 22-coordinate evaluations pin one common decoded stack.
    The list bound follows from the shared row agreement threshold. -/
def L0_4 : ℕ := 708

def commit4 (wd : ℕ) : VerifierProgram (List StackClaim6) :=
  VerifierProgram.readCommitment 22 wd >>= fun _ =>
  draws4E2 43 >>= fun zv =>
  e2Read >>= fun y1 =>
  e2Read >>= fun y2 =>
  pure [(fun pt => eqPt (zv.take 22) pt, y1), (fun pt => eqPt (zv.drop 22) pt, y2)]

def oodZ1 (h : List Ev) : List E2 := ((h.drop (firstCommit h + 1)).take 22).map evVal
def oodZ2 (h : List Ev) : List E2 := ((h.drop (firstCommit h + 23)).take 22).map evVal
def oodY1 (h : List Ev) : E2 := (h[firstCommit h + 45]?.map evVal).getD 0
def oodY2 (h : List Ev) : E2 := (h[firstCommit h + 46]?.map evVal).getD 0

def claim0_1 (h : List Ev) : StackClaim6 := (fun pt => eqPt (oodZ1 h) pt, oodY1 h)
def claim0_2 (h : List Ev) : StackClaim6 := (fun pt => eqPt (oodZ2 h) pt, oodY2 h)

def HasOod4 (h : List Ev) : Prop := commits h ≠ [] ∧ firstCommit h + 47 ≤ h.length

theorem HasOod4.append {h : List Ev} (hp : HasOod4 h) (l : List Ev) : HasOod4 (h ++ l) :=
  ⟨by rw [commits_app]; exact fun he => hp.1 (List.append_eq_nil_iff.mp he).1,
   by rw [firstCommit_append l hp.1, List.length_append]; have := hp.2; omega⟩

theorem claim0_1_append {h : List Ev} (hp : HasOod4 h) (l : List Ev) :
    claim0_1 (h ++ l) = claim0_1 h := by
  have hf := firstCommit_append l hp.1; have hl := hp.2
  unfold claim0_1 oodZ1 oodY1
  rw [hf, List.getElem?_append_left (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

theorem claim0_2_append {h : List Ev} (hp : HasOod4 h) (l : List Ev) :
    claim0_2 (h ++ l) = claim0_2 h := by
  have hf := firstCommit_append l hp.1; have hl := hp.2
  unfold claim0_2 oodZ2 oodY2
  rw [hf, List.getElem?_append_left (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

/-- Candidates of a history: ball members satisfying BOTH OOD claims (`claim0_1` and `claim0_2`). -/
noncomputable def cands4 (h : List Ev) : Set Stack :=
  {q | q ∈ ball4 h ∧ (claim0_1 h).Holds 22 q ∧ (claim0_2 h).Holds 22 q}

/-- Pin predicate: both OOD answers are present and at most one candidate survives. -/
def pinned4 (h : List Ev) : Prop :=
  HasOod4 h ∧ (cands4 h).Subsingleton

theorem cands4_append {h : List Ev} (hp : HasOod4 h) (l : List Ev) :
    cands4 (h ++ l) = cands4 h := by
  unfold cands4
  rw [ball4_append hp.1 l, claim0_1_append hp l, claim0_2_append hp l]

theorem pinned4_append {h : List Ev} (hp : pinned4 h) (l : List Ev) :
    pinned4 (h ++ l) :=
  ⟨hp.1.append l, by rw [cands4_append hp.1 l]; exact hp.2⟩

/-- Weight evaluation on a 22-variable stack. -/
noncomputable def evalS22 (w : List E2 → E2) (q : Stack) : E2 :=
  ∑ x : Fin (2 ^ 22), w (boolPt 22 x) * algebraMap K E2 (q x)

noncomputable def tabQ22 (q : Stack) : (Fin 22 → Bool) → E2 :=
  fun b => algebraMap K E2 (q (bitsToNat b))

theorem boolPt_bits22 (b : Fin 22 → Bool) :
    boolPt 22 (bitsToNat b) = List.ofFn fun i : Fin 22 => if b i then (1 : E2) else 0 := by
  rw [Lvm6.Whir.boolPt_eq]
  exact List.ofFn_inj.mpr (funext fun i => by rw [testBit_bitsToNat])

theorem evalS22_eq_mle (u : Fin 22 → E2) (q : Stack) :
    evalS22 (fun pt => eqPt (List.ofFn u) pt) q = Lvm6.Whir.mleEval u (tabQ22 q) := by
  unfold evalS22
  rw [← (bitsEquiv 22).sum_comp]
  simp only [Lvm6.Whir.mleEval, Lvm6.Whir.mlePoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [bitsEquiv_val, boolPt_bits22, Lvm6.Whir.eqPt_ofFn, mul_comm]
  unfold tabQ22
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  by_cases hb : b i
  · simp only [hb, ↓reduceIte, mul_one, CharTwo.add_self_eq_zero, mul_zero, add_zero, MvPolynomial.eval_X]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one,
      map_sub, MvPolynomial.eval_X, map_one]
    rw [CharTwo.sub_eq_add]

theorem dec4_periodic (U : Tup E2 (0 + 8)) (x : ℕ) :
    dec4 U x = dec4 U (bitsToNat fun i : Fin 22 => x.testBit i) := by
  have e1 : (fun i : Fin (0 + 8) => (bitsToNat fun i : Fin 22 => x.testBit i).testBit (14 + i)) =
      fun i : Fin (0 + 8) => x.testBit (14 + i) := funext fun i =>
    testBit_bitsToNat (fun i : Fin 22 => x.testBit i) (Fin.natAdd 14 i)
  have e2 : (fun i : Fin 14 => (bitsToNat fun i : Fin 22 => x.testBit i).testBit i) =
      fun i : Fin 14 => x.testBit i := funext fun i =>
    testBit_bitsToNat (fun i : Fin 22 => x.testBit i) (Fin.castAdd 8 i)
  show _ = (lowMsgF 14 (U fun i => (bitsToNat fun i : Fin 22 => x.testBit i).testBit (14 + i))
    fun i => (bitsToNat fun i : Fin 22 => x.testBit i).testBit i).re
  rw [e1, e2]; rfl

theorem tabQ22_ne {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {q q' : Stack}
    (hq : q ∈ ballC4 cs) (hq' : q' ∈ ballC4 cs) (hne : q ≠ q') :
    tabQ22 q ≠ tabQ22 q' := by
  obtain ⟨U, -, rfl⟩ := hq
  obtain ⟨U', -, rfl⟩ := hq'
  intro ht; apply hne; funext x
  rw [dec4_periodic U x, dec4_periodic U' x]
  exact (algebraMap K E2).injective (congrFun ht (fun i : Fin 22 => x.testBit i))

/-- 2-OOD separation: no two distinct ball members agree on BOTH `u1` and `u2`. -/
def GoodW2 (u : Fin 44 → E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) : Prop :=
  let u1 : Fin 22 → E2 := fun i => u ⟨i.val, by omega⟩
  let u2 : Fin 22 → E2 := fun i => u ⟨22 + i.val, by omega⟩
  ∀ q ∈ ballC4 cs, ∀ q' ∈ ballC4 cs, q ≠ q' →
    evalS22 (fun pt => eqPt (List.ofFn u1) pt) q ≠ evalS22 (fun pt => eqPt (List.ofFn u1) pt) q' ∨
    evalS22 (fun pt => eqPt (List.ofFn u2) pt) q ≠ evalS22 (fun pt => eqPt (List.ofFn u2) pt) q'

open Classical in
theorem card_collide2_le (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    (univ.filter fun u : Fin 44 → E2 => ¬ GoodW2 u cs).card ≤
      Nat.choose L0_4 2 * (22 * 22) * Fintype.card E2 ^ 42 := by
  set B := (ballC4_finite cs).toFinset
  let split44 : (Fin 44 → E2) ≃ (Fin 22 → E2) × (Fin 22 → E2) :=
    { toFun := fun u => (fun i => u ⟨i.val, by omega⟩, fun i => u ⟨22 + i.val, by omega⟩)
      invFun := fun p i => if h : i.val < 22 then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - 22, by omega⟩
      left_inv := fun u => by
        funext i; dsimp only
        by_cases h : i.val < 22
        · rw [dite_eq_left h]
        · rw [dite_eq_right h]; congr 1; apply Fin.ext; simp; omega
      right_inv := fun ⟨u1, u2⟩ => by ext i <;> simp }
  let bad : Finset Stack → Finset (Fin 44 → E2) := fun s =>
    univ.filter fun u => ∃ q ∈ s, ∃ q' ∈ s, q ≠ q' ∧
      Lvm6.Whir.mleEval (split44 u).1 (tabQ22 q) = Lvm6.Whir.mleEval (split44 u).1 (tabQ22 q') ∧
      Lvm6.Whir.mleEval (split44 u).2 (tabQ22 q) = Lvm6.Whir.mleEval (split44 u).2 (tabQ22 q')
  have hsub : (univ.filter fun u : Fin 44 → E2 => ¬ GoodW2 u cs) ⊆
      (B.powersetCard 2).biUnion bad := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodW2, not_forall, not_or, not_not,
      exists_prop] at hu
    obtain ⟨q, hq, q', hq', hne, he1, he2⟩ := hu
    refine Finset.mem_biUnion.mpr ⟨{q, q'}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (ballC4_finite cs).mem_toFinset.mpr hq
      · rw [Finset.mem_singleton.mp hr]; exact (ballC4_finite cs).mem_toFinset.mpr hq'
    · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨q, by simp, q', by simp, hne, ?_, ?_⟩
      · rwa [evalS22_eq_mle, evalS22_eq_mle] at he1
      · rwa [evalS22_eq_mle, evalS22_eq_mle] at he2
  have hbad : ∀ s ∈ B.powersetCard 2, (bad s).card ≤ 22 * 22 * Fintype.card E2 ^ 42 := by
    intro s hs
    obtain ⟨hsB, hs2⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨q, q', hne, rfl⟩ := Finset.card_eq_two.mp hs2
    have hq := (ballC4_finite cs).mem_toFinset.mp (hsB (Finset.mem_insert_self q {q'}))
    have hq' := (ballC4_finite cs).mem_toFinset.mp
      (hsB (Finset.mem_insert_of_mem (Finset.mem_singleton_self q')))
    have h1 := Lvm6.Whir.card_mle_eq_le (tabQ22_ne hq hq' hne)
    set S1 := univ.filter fun v : Fin 22 → E2 => Lvm6.Whir.mleEval v (tabQ22 q) = Lvm6.Whir.mleEval v (tabQ22 q')
    have hinj : (bad {q, q'}).card ≤ (S1 ×ˢ S1).card := by
      refine Finset.card_le_card_of_injOn split44 (fun u hu => ?_) split44.injective.injOn
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, bad] at hu
      obtain ⟨a, ha, b, hb, hab, he1, he2⟩ := hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, S1]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact ⟨he1, he2⟩
      · exact ⟨he1.symm, he2.symm⟩
      · exact absurd rfl hab
    rw [Finset.card_product] at hinj
    calc (bad {q, q'}).card ≤ S1.card * S1.card := hinj
      _ ≤ (22 * Fintype.card E2 ^ 21) * (22 * Fintype.card E2 ^ 21) := Nat.mul_le_mul h1 h1
      _ = 22 * 22 * Fintype.card E2 ^ 42 := by ring
  calc _ ≤ ((B.powersetCard 2).biUnion bad).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ B.powersetCard 2, (bad s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ B.powersetCard 2, 22 * 22 * Fintype.card E2 ^ 42 := Finset.sum_le_sum hbad
    _ = B.card.choose 2 * (22 * 22 * Fintype.card E2 ^ 42) := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    _ ≤ Nat.choose L0_4 2 * (22 * 22 * Fintype.card E2 ^ 42) :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (ballC4_card cs))
    _ = _ := by ring

noncomputable def eOod4_0 : ℝ≥0∞ :=
  ((Nat.choose L0_4 2 * (22 * 22) : ℕ) : ℝ≥0∞) / ((Fintype.card E2 : ℝ≥0∞) ^ 2)

theorem eOod4_0_le : eOod4_0 ≤ ε4 := by
  unfold eOod4_0 ε4 LogCapProfile.εIB_enn profile4_120 epsIBNum4_120
  rw [card_E2, show ((2 ^ 128 : ℕ) : ℝ≥0∞) ^ 2 = (2 : ℝ≥0∞) ^ 256 by norm_num,
    div_eq_mul_inv, ENNReal.inv_pow]
  have h1 : (2 : ℝ≥0∞)⁻¹ ^ 256 = (2 : ℝ≥0∞)⁻¹ ^ 117 * (2 : ℝ≥0∞)⁻¹ ^ 139 := by ring
  rw [h1, ← mul_assoc]
  gcongr
  have hnum : Nat.choose L0_4 2 * (22 * 22) ≤ 1895 * 2 ^ 117 := by
    unfold L0_4; decide +kernel
  have hcast : ((Nat.choose L0_4 2 * (22 * 22) : ℕ) : ℝ≥0∞) ≤ ((1895 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 117 := by
    have h0 : ((Nat.choose L0_4 2 * (22 * 22) : ℕ) : ℝ≥0∞) ≤ ((1895 * 2 ^ 117 : ℕ) : ℝ≥0∞) :=
      Nat.cast_le.mpr hnum
    rw [show ((1895 * 2 ^ 117 : ℕ) : ℝ≥0∞) = ((1895 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 117 by
      rw [Nat.cast_mul, Nat.cast_pow]; simp only [Nat.cast_ofNat]] at h0
    exact h0
  calc ((Nat.choose L0_4 2 * (22 * 22) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 117
      ≤ (((1895 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 117) * (2 : ℝ≥0∞)⁻¹ ^ 117 := by gcongr
    _ = ((1895 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 117 * (2 : ℝ≥0∞)⁻¹ ^ 117) := by ring
    _ = ((1895 : ℕ) : ℝ≥0∞) := by rw [two_pow_mul_inv_pow, mul_one]

theorem eOod4_0_lt_one : eOod4_0 < 1 := eOod4_0_le.trans_lt ε4_lt_one

open Classical in
theorem grpTE_goodW2_le (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    grpTE E2 (2 ^ 64) 43 (fun u => ¬ GoodW2 u cs) ≤ eOod4_0 := by
  rw [grpTE_eq]
  have hthr : thrP (2 ^ 64) = 1 := by
    unfold thrP
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.div_self (pow_ne_zero 64 two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  have hne : (Fintype.card E2 : ℝ≥0∞) ≠ 0 := by rw [card_E2]; positivity
  have hnt : (Fintype.card E2 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc thrP (2 ^ 64) * (((univ.filter fun u : Fin (43 + 1) → E2 => ¬ GoodW2 u cs).card : ℝ≥0∞) /
          (Fintype.card E2 : ℝ≥0∞) ^ (43 + 1))
      = ((univ.filter fun u : Fin 44 → E2 => ¬ GoodW2 u cs).card : ℝ≥0∞) /
          (Fintype.card E2 : ℝ≥0∞) ^ 44 := by rw [hthr, one_mul]
    _ ≤ ((Nat.choose L0_4 2 * (22 * 22) * Fintype.card E2 ^ 42 : ℕ) : ℝ≥0∞) /
          (Fintype.card E2 : ℝ≥0∞) ^ 44 := by
        gcongr; exact_mod_cast card_collide2_le cs
    _ = ((Nat.choose L0_4 2 * (22 * 22) : ℕ) : ℝ≥0∞) * (Fintype.card E2 : ℝ≥0∞) ^ 42 /
          ((Fintype.card E2 : ℝ≥0∞) ^ 2 * (Fintype.card E2 : ℝ≥0∞) ^ 42) := by
        push_cast; congr 1; ring
    _ = eOod4_0 := by
        unfold eOod4_0
        rw [ENNReal.mul_div_mul_right _ _ (pow_ne_zero 42 hne) (ENNReal.pow_ne_top hnt)]

theorem commit4_run {wd : ℕ} {l : List Ev} {c0 : List StackClaim6}
    (h : (commit4 wd).after l = some (.ret c0)) :
    ∃ (W : LeanVM.Protocol.Compile.Word) (cs : List E) (y1 y2 : E),
      l = [Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2] ∧
      cs.length = 44 ∧
      c0 = [(fun pt => eqPt ((cs.map e2OfE).take 22) pt, e2OfE y1),
            (fun pt => eqPt ((cs.map e2OfE).drop 22) pt, e2OfE y2)] := by
  unfold commit4 at h
  rw [draws4E2_eq_drawN] at h
  obtain ⟨_, l1, r1, rfl, h1, hA⟩ := after_bind_ret h
  obtain ⟨W, rfl⟩ := readCommitment_run h1
  obtain ⟨zv, l2, r2, rfl, h2, hB⟩ := after_bind_ret hA
  obtain ⟨cs, l2', hcs, rfl, h2'⟩ := drawN_run 44 l2 h2
  obtain ⟨rfl, hzv⟩ := after_ret_eq h2'
  injection hzv with hzv
  subst hzv
  obtain ⟨y1, l3, r3, rfl, h3, hC⟩ := after_bind_ret hB
  obtain ⟨y1', rfl, rfl⟩ := e2Read_run h3
  obtain ⟨y2, l4, r4, rfl, h4, hD⟩ := after_bind_ret hC
  obtain ⟨y2', rfl, rfl⟩ := e2Read_run h4
  obtain ⟨rfl, hc0⟩ := after_ret_eq hD
  injection hc0 with hc0
  refine ⟨W, cs, y1', y2', by simp, hcs, hc0⟩

theorem claim0_4_run {wd : ℕ} (W : LeanVM.Protocol.Compile.Word) (cs : List E) (y1 y2 : E) (hcs : cs.length = 44) :
    let h := [Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2]
    HasOod4 h ∧
    claim0_1 h = (fun pt => eqPt ((cs.map e2OfE).take 22) pt, e2OfE y1) ∧
    claim0_2 h = (fun pt => eqPt ((cs.map e2OfE).drop 22) pt, e2OfE y2) ∧
    oodZ1 h = (cs.map e2OfE).take 22 ∧
    oodZ2 h = (cs.map e2OfE).drop 22 := by
  dsimp only
  have hf : firstCommit ([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2]) = 0 := rfl
  have hz1 : ((([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2]).drop 1).take 22).map evVal =
      (cs.map e2OfE).take 22 := by
    simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
    rw [List.take_append_of_le_length (by simp [hcs]), List.map_take, List.map_map]; rfl
  have hz2 : ((([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2]).drop 23).take 22).map evVal =
      (cs.map e2OfE).drop 22 := by
    simp only [List.cons_append, List.nil_append, List.drop_succ_cons]
    rw [List.drop_append_of_le_length (by simp [hcs]), List.take_append_of_le_length (by simp [hcs]),
      List.take_of_length_le (by simp [hcs]), List.map_drop, List.map_map]; rfl
  have hy1 : (([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2])[0 + 45]?.map evVal).getD 0 = e2OfE y1 := by
    rw [List.append_assoc, List.getElem?_append_right (by simp), List.getElem?_append_right (by simp [hcs])]
    simp [hcs, evVal]
  have hy2 : (([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2])[0 + 46]?.map evVal).getD 0 = e2OfE y2 := by
    rw [List.append_assoc, List.getElem?_append_right (by simp), List.getElem?_append_right (by simp [hcs])]
    simp [hcs, evVal]
  refine ⟨⟨by simp [commits], by rw [hf]; simp [hcs]⟩, ?_, ?_, ?_, ?_⟩
  · unfold claim0_1 oodZ1 oodY1; rw [hf, hz1, hy1]
  · unfold claim0_2 oodZ2 oodY2; rw [hf, hz2, hy2]
  · unfold oodZ1; rw [hf, hz1]
  · unfold oodZ2; rw [hf, hz2]

theorem multiaffine_eqPt22 (a : List E2) (ha : a.length = 22) (v : E2) :
    StackClaim6.Multiaffine 22 (fun pt => eqPt a pt, v) := by
  intro pt hpt
  rw [← (bitsEquiv 22).sum_comp]
  have heq : ∀ b : Fin 22 → Bool,
      eqPt a (boolPt 22 (bitsEquiv 22 b)) * eqPt (boolPt 22 (bitsEquiv 22 b)) pt =
        eqPt a (List.ofFn fun i : Fin 22 => if b i then (1 : E2) else 0) *
          eqPt (List.ofFn fun i : Fin 22 => if b i then (1 : E2) else 0) pt := fun b => by
    rw [bitsEquiv_val, boolPt_bits22]
  have h1 : ∀ (x y : Fin 22 → E2), eqPt (List.ofFn x) (List.ofFn y) =
      ∑ b : Fin 22 → Bool, eqPt (List.ofFn x) (List.ofFn fun i => if b i then (1 : E2) else 0) *
        eqPt (List.ofFn fun i => if b i then (1 : E2) else 0) (List.ofFn y) := fun x y => by
    simp only [Lvm6.eqPt_ofFn]
    have hbit : ∀ b : Fin 22 → Bool, (fun i : Fin 22 => if b i then (1 : E2) else 0) = Lvm6.Ring.bitV b :=
      fun _ => rfl
    simp only [hbit]
    have hm := Lvm6.Ring.sum_eqP_mul_eqP x y
    exact hm.symm
  obtain ⟨xa, rfl⟩ : ∃ xa : Fin 22 → E2, a = List.ofFn xa :=
    ⟨fun i => a[i.val]'(by omega), List.ext_getElem (by simp [ha]) fun i h1 h2 => by simp only [List.getElem_ofFn]⟩
  obtain ⟨xp, rfl⟩ : ∃ xp : Fin 22 → E2, pt = List.ofFn xp :=
    ⟨fun i => pt[i.val]'(by omega), List.ext_getElem (by simp [hpt]) fun i h1 h2 => by simp only [List.getElem_ofFn]⟩
  dsimp only
  rw [h1 xa xp]
  exact Finset.sum_congr rfl fun b _ => (heq b).symm

theorem multiaffine_sum22 {ι : Type} (s : Finset ι) (a : ι → E2) (p : ι → List E2)
    (hp : ∀ i ∈ s, (p i).length = 22) (v : E2) :
    StackClaim6.Multiaffine 22 (fun pt => ∑ i ∈ s, a i * eqPt (p i) pt, v) := by
  intro pt hpt
  have hterm : ∀ i ∈ s, a i * eqPt (p i) pt =
      ∑ x : Fin (2 ^ 22), (a i * eqPt (p i) (boolPt 22 x)) * eqPt (boolPt 22 x) pt := fun i hi => by
    have hm : eqPt (p i) pt = ∑ x : Fin (2 ^ 22), eqPt (p i) (boolPt 22 x) * eqPt (boolPt 22 x) pt :=
      multiaffine_eqPt22 (p i) (hp i hi) 0 pt hpt
    rw [hm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  dsimp only
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul]

/-- Helper: `e2Read` preserves any `Inv (commits h)` at `εmax = ε4`. -/
noncomputable def e2ReadInvSpec (Inv : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word) → Prop) :
    Spec e2Read (fun h => Inv (commits h)) (fun _ h => Inv (commits h)) ε4 0 0 :=
  (readFSpec chalE2T.toChalIface (Inv := Inv) (εmax := ε4) zero_le).mono
    (fun _ h => h) (fun _ _ h => h) le_rfl le_rfl le_rfl

/-- **Soundness of 4-ary 2-OOD commit (`commitSpec4`)**: reaches `pinned4` (`|cands4| ≤ 1`) with
`c0 = [claim0_1 h, claim0_2 h]`, `(commits h).length = 1`, and multiaffine OOD claims, at `ε4, L = 0, T = 0`! -/
noncomputable def commitSpec4 (wd : ℕ) :
    Spec (commit4 wd) (fun h => h = [])
      (fun c0 h => (commits h).length = 1 ∧ pinned4 h ∧ c0 = [claim0_1 h, claim0_2 h] ∧
        ∀ c ∈ c0, c.Multiaffine 22) ε4 0 0 := by
  have hInner : Spec (commit4 wd) (fun h => h = [])
      (fun c0 h => (commits h).length = 1 ∧
        ∃ zv : List E2, zv.length = 44 ∧ GoodW2 (gv zv) (commits h) ∧
          ∃ y1 y2 : E2, c0 = [(fun pt => eqPt (zv.take 22) pt, y1), (fun pt => eqPt (zv.drop 22) pt, y2)])
      ε4 0 0 := by
    unfold commit4
    refine (Spec.commitP (Post := fun _ h => (commits h).length = 1) (T := eOod4_0) 22 wd
      (fun h₀ W hP _ => by subst hP; simp [commits]) eOod4_0_le).bind' fun _ => ?_
    refine (((draws4E2Spec 43 (fun cs => cs.length = 1)
      (fun u cs => cs.length = 1 ∧ GoodW2 u cs) eOod4_0 eOod4_0_lt_one fun cs hI =>
        (grpTE_mono E2 fun u hu h => hu ⟨hI, h⟩).trans (grpTE_goodW2_le cs)).traceAnd
      (fun zv _ => zv.length = 44)
      (fun _ l zv _ _ ha => by
        rw [draws4E2_eq_drawN] at ha
        obtain ⟨cs, _, hcs, _, hr⟩ := drawN_run 44 l ha
        obtain ⟨_, hzv⟩ := after_ret_eq hr
        have hEq : zv = cs.map e2OfE := by simpa using hzv
        simp [hEq, hcs])).mono
      (fun _ h => h) (fun _ _ h => h) eOod4_0_le le_rfl le_rfl).bind' fun zv => ?_
    refine (e2ReadInvSpec (fun cs => (cs.length = 1 ∧ GoodW2 (gv zv) cs) ∧ zv.length = 44)).bind' fun y1 => ?_
    refine (e2ReadInvSpec (fun cs => (cs.length = 1 ∧ GoodW2 (gv zv) cs) ∧ zv.length = 44)).bind' fun y2 => ?_
    exact (Spec.ret _).mono (fun _ ⟨⟨hl, hg⟩, hzl⟩ => ⟨hl, zv, hzl, hg, y1, y2, rfl⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  refine (hInner.traceAnd
    (fun c0 h => HasOod4 h ∧ c0 = [claim0_1 h, claim0_2 h] ∧
      (oodZ1 h).length = 22 ∧ (oodZ2 h).length = 22 ∧
      ∀ zv y1 y2, zv.length = 44 →
        c0 = [(fun pt => eqPt (zv.take 22) pt, y1), (fun pt => eqPt (zv.drop 22) pt, y2)] →
        GoodW2 (gv zv) (commits h) → (cands4 h).Subsingleton)
    (fun h₀ l c0 hpre _ ha => by
      subst hpre; simp only [List.nil_append]
      obtain ⟨W, cs, y1, y2, rfl, hcs, hc0⟩ := commit4_run ha
      obtain ⟨hood, h1, h2, hz1, hz2⟩ := claim0_4_run W cs y1 y2 hcs
      refine ⟨hood, by rw [hc0, h1, h2], by rw [hz1]; simp [hcs], by rw [hz2]; simp [hcs], fun zv y1' y2' hzl heq hgw => ?_⟩
      intro q hq q' hq'
      by_contra hne
      have hEq12 : ([(fun pt : List E2 => eqPt ((cs.map e2OfE).take 22) pt, e2OfE y1),
          (fun pt : List E2 => eqPt ((cs.map e2OfE).drop 22) pt, e2OfE y2)] : List StackClaim6) =
          [(fun pt : List E2 => eqPt (zv.take 22) pt, y1'),
           (fun pt : List E2 => eqPt (zv.drop 22) pt, y2')] :=
        hc0.symm.trans heq
      have hpair := List.cons.inj hEq12
      have hfst : (fun pt => eqPt (zv.take 22) pt) = (fun pt => eqPt ((cs.map e2OfE).take 22) pt) :=
        (congrArg Prod.fst hpair.1).symm
      have hsnd : (fun pt => eqPt (zv.drop 22) pt) = (fun pt => eqPt ((cs.map e2OfE).drop 22) pt) :=
        (congrArg Prod.fst (List.cons.inj hpair.2).1).symm
      have hof1 : List.ofFn (fun i : Fin 22 => gv (k := 44) zv ⟨i.val, by omega⟩) = zv.take 22 := by
        apply List.ext_getElem (by simp [hzl])
        intro i h1' h2'
        simp only [List.length_ofFn] at h1'
        simp only [List.getElem_ofFn, gv, List.getElem_take]
        exact List.getD_eq_getElem zv 0 (by omega)
      have hof2 : List.ofFn (fun i : Fin 22 => gv (k := 44) zv ⟨22 + i.val, by omega⟩) = zv.drop 22 := by
        apply List.ext_getElem (by simp [hzl])
        intro i h1' h2'
        simp only [List.length_ofFn] at h1'
        simp only [List.getElem_ofFn, gv, List.getElem_drop]
        exact List.getD_eq_getElem zv 0 (by omega)
      have hev1 : ∀ r ∈ cands4 ([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2]),
          evalS22 (fun pt => eqPt (List.ofFn fun i : Fin 22 => gv (k := 44) zv ⟨i.val, by omega⟩) pt) r = e2OfE y1 := by
        intro r hr
        rw [hof1]
        have hEq1 := congrFun hfst
        have hr1 : evalS22 (fun pt => eqPt (zv.take 22) pt) r =
            evalS22 (fun pt => eqPt ((cs.map e2OfE).take 22) pt) r := by
          unfold evalS22; refine Finset.sum_congr rfl fun x _ => by dsimp only; rw [hEq1 (boolPt 22 x)]
        rw [hr1]
        have hhr := hr.2.1
        rw [h1] at hhr
        exact hhr
      have hev2 : ∀ r ∈ cands4 ([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2]),
          evalS22 (fun pt => eqPt (List.ofFn fun i : Fin 22 => gv (k := 44) zv ⟨22 + i.val, by omega⟩) pt) r = e2OfE y2 := by
        intro r hr
        rw [hof2]
        have hEq2 := congrFun hsnd
        have hr2 : evalS22 (fun pt => eqPt (zv.drop 22) pt) r =
            evalS22 (fun pt => eqPt ((cs.map e2OfE).drop 22) pt) r := by
          unfold evalS22; refine Finset.sum_congr rfl fun x _ => by dsimp only; rw [hEq2 (boolPt 22 x)]
        rw [hr2]
        have hhr := hr.2.2
        rw [h2] at hhr
        exact hhr
      rcases hgw q hq.1 q' hq'.1 hne with hne1 | hne2
      · exact hne1 ((hev1 q hq).trans (hev1 q' hq').symm)
      · exact hne2 ((hev2 q hq).trans (hev2 q' hq').symm))).mono
      (fun _ h => h) (fun c0 h ⟨⟨hl, zv, hzl, hgw, y1, y2, heq⟩, hood, hc0, hl1, hl2, hsub⟩ => ?_)
      le_rfl le_rfl le_rfl
  refine ⟨hl, ⟨hood, hsub zv y1 y2 hzl heq hgw⟩, hc0, fun c hc => ?_⟩
  rw [hc0] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact multiaffine_eqPt22 (oodZ1 h) hl1 (oodY1 h)
  · exact multiaffine_eqPt22 (oodZ2 h) hl2 (oodY2 h)

end Packed674.Unified
