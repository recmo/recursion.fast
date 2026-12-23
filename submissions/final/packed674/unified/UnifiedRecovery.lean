import UnifiedReduction

namespace Packed674.Unified
open Lvm6
set_option autoImplicit false
set_option maxHeartbeats 1500000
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

open Lvm6.Inner4Ary.Whir4Ext (tree4Leaf sponge4Pure typed4Pure zeroProgQ2_3 virtFn4At
  lad4PStd finLeaf4Std ε4)

-- Structural no-grind lemmas adapted from Lvm6Inner4Whir4Ext.
private inductive IsNG : {α : Type} → VerifierProgram α → Prop where
  | ret {α : Type} (a : α) : IsNG (.ret a)
  | fail {α : Type} : IsNG (.fail : VerifierProgram α)
  | read {α : Type} {k : E → VerifierProgram α} : (∀ x, IsNG (k x)) → IsNG (.read k)
  | sample {α : Type} {k : E → VerifierProgram α} : (∀ c, IsNG (k c)) → IsNG (.sample k)
  | commit {α : Type} {ht w : ℕ} {k : VerifierProgram α} : IsNG k → IsNG (.commit ht w k)
  | query {α : Type} {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram α} : (∀ r, IsNG (k r)) → IsNG (.query i ps k)
  | bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β} :
      IsNG p → (∀ a, IsNG (f a)) → IsNG (p >>= f)

private theorem IsNG.toNoGrind {α : Type} {p : VerifierProgram α} (h : IsNG p) : p.NoGrind := by
  induction h with
  | ret _ => trivial
  | fail => trivial
  | read _ ih => exact ih
  | sample _ ih => exact ih
  | commit _ ih => exact ih
  | query _ ih => exact ih
  | bind _ _ ihp ihf => exact Lvm6.Whir.noGrind_bind ihp ihf

private theorem isNG_of_noGrind {α : Type} : ∀ {p : VerifierProgram α}, p.NoGrind → IsNG p
  | .ret a, _ => .ret a
  | .fail, _ => .fail
  | .read _, h => .read fun x => isNG_of_noGrind (h x)
  | .sample _, h => .sample fun c => isNG_of_noGrind (h c)
  | .grind _ _, h => False.elim h
  | .commit _ _ _, h => .commit (isNG_of_noGrind h)
  | .query _ _ _, h => .query fun r => isNG_of_noGrind (h r)

private theorem isNG_pure {α : Type} (a : α) : IsNG (pure a : VerifierProgram α) := .ret a

private theorem isNG_require (P : Prop) [Decidable P] : IsNG (VerifierProgram.require P) := by
  unfold VerifierProgram.require; split; exact .ret (); exact .fail

private theorem isNG_readScalar : IsNG VerifierProgram.readScalar := .read fun _ => .ret _

private theorem isNG_sampleChallenge : IsNG VerifierProgram.sampleChallenge := .sample fun _ => .ret _

private theorem isNG_e2Read : IsNG e2Read := .bind isNG_readScalar fun _ => .ret _

private theorem isNG_e2Reads : ∀ n, IsNG (e2Reads n)
  | 0 => .ret _
  | n + 1 => .bind isNG_e2Read fun _ => .bind (isNG_e2Reads n) fun _ => .ret _

private theorem isNG_e2Sample (g : ℕ) : IsNG (e2Sample g) :=
  .bind isNG_readScalar fun _ => .bind isNG_sampleChallenge fun _ => .bind (isNG_require _) fun _ => .ret _

private theorem isNG_e2Samples (g : ℕ) : ∀ n, IsNG (e2Samples g n)
  | 0 => .ret _
  | n + 1 => .bind (isNG_e2Sample g) fun _ => .bind (isNG_e2Samples g n) fun _ => .ret _

private theorem isNG_kReads : ∀ n, IsNG (Lvm6.K.kReads n)
  | 0 => .ret _
  | n + 1 => .bind (.bind isNG_readScalar fun _ => .ret _) fun _ => .bind (isNG_kReads n) fun _ => .ret _

private theorem isNG_dDraws : ∀ n, IsNG (Lvm6.K.dDraws n)
  | 0 => .ret _
  | n + 1 => .bind (.bind isNG_sampleChallenge fun _ => .ret _) fun _ => .bind (isNG_dDraws n) fun _ => .ret _

private theorem isNG_gPoint (g n : ℕ) : IsNG (Lvm6.K.gPoint g n) :=
  .bind (isNG_e2Sample g) fun _ => .bind (isNG_dDraws n) fun _ => .ret _

private theorem isNG_roundPolyE2 (count : ℕ) (claim : E2) : ∀ r, IsNG (roundPolyE2 count claim r)
  | none => .bind isNG_e2Read fun _ => .bind (isNG_e2Reads _) fun _ => .ret _
  | some _ => .bind (isNG_e2Reads _) fun _ => .ret _

private theorem isNG_sumcheckE2 (g : ℕ) (count : ℕ) :
    ∀ (rs : List (Option E2)) (claim : E2), IsNG (sumcheckE2 g claim count rs)
  | [], _ => .ret _
  | r :: rs, claim => .bind (isNG_roundPolyE2 count claim r) fun _ =>
      .bind (isNG_e2Sample g) fun _ => .bind (isNG_sumcheckE2 g count rs _) fun _ => .ret _

private theorem isNG_packRoundsN (g : ℕ) : ∀ (rs : List E2) (v : E2), IsNG (Lvm6.KPack.packRoundsN g rs v)
  | [], _ => .ret _
  | r :: rs, v => .bind (isNG_roundPolyE2 3 v (some r)) fun _ =>
      .bind (isNG_e2Sample g) fun _ => .bind (isNG_packRoundsN g rs _) fun _ => .ret _

private theorem isNG_drawN {α : Type} : ∀ (n : ℕ) (f : List E → VerifierProgram α),
    (∀ cs, IsNG (f cs)) → IsNG (Lvm6.drawN n f)
  | 0, _, hf => hf []
  | n + 1, f, hf => .sample fun c => isNG_drawN n (fun cs => f (c :: cs)) fun cs => hf (c :: cs)

private theorem isNG_draws6P (pw : E → Prop) [DecidablePred pw] (k : ℕ) : IsNG (Lvm6.draws6P pw k) := by
  unfold Lvm6.draws6P
  exact .sample fun c => by split; exact isNG_drawN k _ fun _ => .ret _; exact .fail

private theorem isNG_grp6T (T k : ℕ) : IsNG (Lvm6.grp6T T k) :=
  .bind isNG_readScalar fun _ => isNG_draws6P _ k

private theorem isNG_sampleChallenges : ∀ n, IsNG (VerifierProgram.sampleChallenges n)
  | 0 => .ret _
  | n + 1 => .bind isNG_sampleChallenge fun _ => .bind (isNG_sampleChallenges n) fun _ => .ret _

private theorem isNG_readFs (I : ChalIface E2) (hR : IsNG (readF I)) : ∀ n, IsNG (readFs I n)
  | 0 => .ret _
  | n + 1 => .bind hR fun _ => .bind (isNG_readFs I hR n) fun _ => .ret _

private theorem isNG_roundsPT (T : ℕ) : ∀ n, IsNG (roundsPT chalE2T T n)
  | 0 => .ret _
  | n + 1 => .bind
      (.bind isNG_e2Read fun _ => .bind isNG_e2Read fun _ => .bind isNG_e2Read fun _ =>
        .bind isNG_e2Read fun _ => .bind (isNG_grp6T T 1) fun _ => .ret _) fun _ =>
      .bind (isNG_roundsPT T n) fun _ => .ret _

private theorem isNG_sumP (g : ℕ) (Φ M : List E2 → E2) :
    ∀ n τ c, IsNG (Lvm6.Whir.sumP Lvm6.Whir.chalE2 g Φ M n τ c)
  | 0, _, _ => .ret _
  | n + 1, _, _ => .bind isNG_e2Read fun _ => .bind isNG_e2Read fun _ =>
      .bind (.bind isNG_readScalar fun _ => isNG_draws6P _ 0) fun _ => isNG_sumP g Φ M n _ _

private theorem isNG_lad4PStd {n ℓ n' ℓ' : ℕ}
    (M : MidLvS E2 WtE n ℓ n' ℓ') (V : FinLvS E2 WtE n' ℓ')
    (hchk : ∀ a b c, IsNG (V.chk a b c))
    (w : WtE.Wt (0 + ℓ)) (σ : E2) : IsNG (lad4PStd M V w σ) := by
  unfold lad4PStd tailP2_4ary finPS
  refine .bind (isNG_roundsPT _ _) fun rs => ?_
  refine .bind
    (.bind (isNG_readFs chalE2T.toChalIface (.bind isNG_readScalar fun _ => .ret _) _) fun _ =>
      .bind (.bind isNG_sampleChallenge fun _ => .ret _) fun _ =>
        .bind (.commit (.ret ())) fun _ =>
          .bind (isNG_draws6P _ _) fun _ =>
            .bind isNG_e2Read fun _ =>
              .bind isNG_e2Read fun _ =>
                .bind (isNG_grp6T _ _) fun _ =>
                  .bind (isNG_grp6T _ _) fun _ =>
                    .bind (.query fun _ => .ret _) fun _ => .ret _) fun o => ?_
  refine .bind (isNG_roundsPT _ _) fun rs' => ?_
  refine .bind (isNG_readFs chalE2T.toChalIface (.bind isNG_readScalar fun _ => .ret _) _) fun s => ?_
  refine .bind (.bind isNG_sampleChallenge fun _ => .ret _) fun _ => ?_
  refine .bind (isNG_grp6T _ _) fun qv => ?_
  refine .bind (.query fun _ => .ret _) fun rows => ?_
  split
  · exact hchk _ _ _
  · exact .fail

private theorem isNG_layer6 (κ step : ℕ) (claim : KClaim E2) : IsNG (Lvm6.K.layer6 κ step claim) := by
  unfold Lvm6.K.layer6 Lvm6.KPack.layerTailE2N
  exact .bind (isNG_e2Reads _) fun _ => .bind (isNG_require _) fun _ =>
    .bind (isNG_e2Sample _) fun _ => .bind (isNG_packRoundsN _ _ _) fun _ =>
      .bind (isNG_sumcheckE2 _ _ _ _) fun _ => .bind (isNG_e2Reads _) fun _ =>
        .bind (isNG_require _) fun _ => .bind (isNG_e2Sample _) fun _ => .ret _

private theorem isNG_layers6 (κ : ℕ) (steps : List ℕ) :
    ∀ c : KClaim E2, IsNG (Lvm6.K.layers6 κ steps c) := by
  induction steps with
  | nil => intro _; exact .ret _
  | cons st tl ih => intro c; exact .bind (isNG_layer6 κ st c) ih

private theorem isNG_tree4Leaf (x : Hdr4) : IsNG (tree4Leaf x) := by
  have hHead : ∀ inst o, IsNG (Lvm6.K.kHead6 18 inst o) := fun _ _ =>
    .bind (isNG_gPoint _ _) fun _ => .bind (isNG_layers6 18 _ _) fun _ => .ret _
  have hEnd : ∀ cl, IsNG (Lvm6.K.treeEnd6 18 cl) := fun _ =>
    .bind (isNG_sumcheckE2 _ _ _ _) fun _ =>
      .bind (isNG_e2Reads _) fun _ => .bind (isNG_require _) fun _ => .ret _
  have hTree : IsNG (Lvm6.K.treeProg 18) :=
    .bind (isNG_kReads _) fun _ => .bind (isNG_gPoint _ _) fun _ =>
      .bind (isNG_e2Reads _) fun _ => .bind (isNG_e2Sample _) fun _ =>
        .bind (isNG_e2Reads _) fun _ => .bind (hHead _ _) fun _ =>
          .bind (hEnd _) fun _ => .ret _
  exact .bind hTree fun _ => .ret _

private theorem isNG_layer6D8 (step : ℕ) (c : KClaim E2) : IsNG (layer6D8 12 step c) := by
  unfold layer6D8 Lvm6.KB.layerTailB
  exact .bind (isNG_packRoundsN _ _ _) fun _ =>
    .bind (isNG_sumcheckE2 _ _ _ _) fun _ =>
      .bind (isNG_e2Reads _) fun _ =>
        .bind (isNG_require _) fun _ => .bind (isNG_e2Sample _) fun _ => .ret _

private theorem isNG_layers6D8 (steps : List ℕ) : ∀ c : KClaim E2, IsNG (layers6D8 12 steps c) := by
  induction steps with
  | nil => intro _; exact .ret _
  | cons st tl ih => intro c; exact .bind (isNG_layer6D8 st c) ih

private theorem isNG_sponge4Pure (isB2 : Bool) (x : Hdr4) : IsNG (sponge4Pure isB2 x) := by
  have hHead : ∀ inst o, IsNG (kHead6D8 12 inst o) := fun _ _ =>
    .bind (isNG_gPoint _ _) fun _ => .bind isNG_e2Read fun _ =>
      .bind (isNG_layers6D8 _ _) fun _ => .bind (isNG_sumcheckE2 _ _ _ _) fun _ =>
        .bind isNG_e2Read fun _ => .bind (isNG_require _) fun _ => .ret _
  have hEnd : ∀ cl, IsNG (spongeEnd6D8 12 cl) := fun _ =>
    .bind (isNG_sumcheckE2 _ _ _ _) fun _ =>
      .bind (isNG_e2Reads _) fun _ => .bind (isNG_require _) fun _ => .ret _
  have hCore : ∀ inst o, IsNG (spongeCore6D8 12 inst o) := fun _ _ =>
    .bind (hHead _ _) fun _ => .bind (hEnd _) fun _ => .ret _
  have hSp : IsNG (spCaller6D8 12) :=
    .bind (isNG_e2Samples _ _) fun _ => .bind (isNG_e2Reads _) fun _ => .bind (hCore _ _) fun _ => .ret _
  have hLk : IsNG (ksLinkProg2 isB2) :=
    .bind (isNG_e2Samples _ _) fun _ => .bind (isNG_sumcheckE2 _ _ _ _) fun _ =>
      .bind (isNG_e2Reads _) fun _ => .bind (isNG_require _) fun _ => .ret _
  exact .bind (.bind hSp fun _ => .bind hLk fun _ => .ret _) fun _ => .ret _

private theorem isNG_typed4Pure (isB2 : Bool) (x : Hdr4) : IsNG (typed4Pure isB2 x) := by
  have hZ : IsNG zeroProgQ2_3 :=
    .bind (isNG_e2Samples _ _) fun _ => .bind (isNG_sumcheckE2 _ _ _ _) fun _ =>
      .bind (isNG_e2Reads _) fun _ => .bind (isNG_require _) fun _ => .ret _
  have hW : ∀ rx v, IsNG (wire2Inner4Prog isB2 (virtFn4At layLeaf4 layPure4 isB2 x) rx v) := fun _ _ =>
    .bind (isNG_e2Sample _) fun _ => .bind (isNG_sumcheckE2 _ _ _ _) fun _ =>
      .bind (isNG_e2Reads _) fun _ => .bind (isNG_e2Reads _) fun _ =>
        .bind (isNG_e2Reads _) fun _ => .bind (isNG_require _) fun _ => .ret _
  have hQ : ∀ rxy vP vL, IsNG (qaccBothProg (tiPure4Of layLeaf4 layPure4).Q (tiPure4Of layLeaf4 layPure4).lay
      (tiLeaf4Of layLeaf4).Q (tiLeaf4Of layLeaf4).lay x.accIn.2 x.accIn.1 rxy vP vL) := fun _ _ _ =>
    .bind (isNG_e2Samples _ _) fun _ => .bind (isNG_e2Reads _) fun _ =>
      .bind (isNG_e2Sample _) fun _ => isNG_require _
  exact .bind (isNG_require _) fun _ =>
    .bind (.bind hZ fun _ => .bind (hW _ _) fun _ => .bind (hQ _ _ _) fun _ => .ret _) fun _ => .ret _

private theorem isNG_commit4 (wd : ℕ) : IsNG (commit4 wd) :=
  .bind (.commit (.ret ())) fun _ =>
    .bind (isNG_draws6P _ _) fun _ => .bind isNG_e2Read fun _ => .bind isNG_e2Read fun _ => .ret _

private theorem isNG_batch (gBatch : ℕ) (sl : List SliceClaim) (st : List StackClaim6) : IsNG (batch gBatch sl st) :=
  .bind (.bind isNG_sampleChallenge fun _ => .ret _) fun _ =>
    .bind isNG_readScalar fun _ =>
      .bind (isNG_sampleChallenges _) fun _ => .bind (isNG_require _) fun _ => .ret _

theorem reductions_noGrind (x y : Hdr4) (c0 : List StackClaim6) :
    (reductions x y c0).NoGrind := by
  refine IsNG.toNoGrind ?_
  exact .bind (isNG_tree4Leaf y) fun t =>
    .bind (isNG_sponge4Pure true x) fun s =>
    .bind (isNG_typed4Pure true x) fun ty =>
    .bind (isNG_batch 17 (slices t s) (claims c0 t s ty)) fun cl =>
      isNG_lad4PStd initial finLeaf4Std (fun _ _ _ => isNG_sumP 2 _ _ 9 [] _) (w₀4 cl) cl.2

theorem program_noGrind (x y : Hdr4) : (program x y).NoGrind :=
  Lvm6.Whir.noGrind_bind (isNG_commit4 194).toNoGrind (reductions_noGrind x y)

/-- Any `NoGrind` program trivially preserves a history-append-closed invariant `Inv` with `V = 0`. -/
private noncomputable def trivSpec4 {α : Type} {p : VerifierProgram α} (hng : p.NoGrind)
    (Inv : List Ev → Prop) (hApp : ∀ h l, Inv h → Inv (h ++ l)) :
    Spec p Inv (fun _ h => Inv h) ε4 0 0 where
  D h₀ l := Inv (h₀ ++ l)
  V h₀ l := by classical exact if Inv (h₀ ++ l) then 0 else 1
  le_one h₀ l := by classical split_ifs <;> simp
  start_D _ hp := by simpa using hp
  start_V h₀ hp := by classical simp [hp]
  read _ _ _ hD := by rw [← List.append_assoc]; exact hApp _ _ hD
  grind _ ha _ := absurd (Lvm6.Whir.noGrind_after hng ha) id
  commit _ _ _ _ hD := by rw [← List.append_assoc]; exact hApp _ _ hD
  sample {h₀ l _} _ _ := by
    classical
    split_ifs with hI
    · have h0 : ∀ c : E, (if Inv (h₀ ++ (l ++ [Ev.sample c])) then (0 : ℝ≥0∞) else 1) = 0 := fun c =>
        ite_eq_left (by rw [← List.append_assoc]; exact hApp _ _ hI)
      have hsum : (∑ c : E, if Inv (h₀ ++ (l ++ [Ev.sample c])) then (0 : ℝ≥0∞) else 1) = 0 :=
        Finset.sum_eq_zero fun c _ => h0 c
      rw [hsum, mul_zero]
    · have hle : ∑ c : E, (if Inv (h₀ ++ (l ++ [Ev.sample c])) then (0 : ℝ≥0∞) else 1) ≤ Fintype.card E := by
        calc ∑ c : E, (if Inv (h₀ ++ (l ++ [Ev.sample c])) then (0 : ℝ≥0∞) else 1)
            ≤ ∑ _c : E, (1 : ℝ≥0∞) := Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
          _ = Fintype.card E := by simp
      calc (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ c : E, (if Inv (h₀ ++ (l ++ [Ev.sample c])) then (0 : ℝ≥0∞) else 1)
          ≤ (Fintype.card E : ℝ≥0∞)⁻¹ * Fintype.card E := mul_le_mul_of_nonneg_left hle zero_le
        _ = 1 := by rw [LeanVM.Protocol.card_E, ENNReal.inv_mul_cancel (by positivity) (by finiteness)]
  query {h₀ l _ _ _ _} _ _ _ := by
    classical
    by_cases hI : Inv (h₀ ++ l)
    · rw [ite_eq_left hI, ite_eq_left (by rw [← List.append_assoc]; exact hApp _ _ hI)]
    · rw [ite_eq_right hI]; split_ifs <;> simp
  moveEnd _ _ _ hnD := by classical simp [hnD]
  retEnd _ _ hnD := by classical simp [hnD]
  retDoom _ _ hD := by classical simp [hD]
  post _ _ hD := hD
  bound _ _ _ hD := by classical simp [hD]

/-- Classical case split on a precondition predicate `P` inside `Spec`. -/
private noncomputable def specCase4 {α : Type} {p : VerifierProgram α}
    {Pre : List Ev → Prop} {Q : α → List Ev → Prop} (P : List Ev → Prop)
    (S₁ : Spec p (fun h => Pre h ∧ P h) Q ε4 0 0)
    (S₂ : Spec p (fun h => Pre h ∧ ¬ P h) Q ε4 0 0) :
    Spec p Pre Q ε4 0 0 :=
  (Spec.exPre (Pre := fun b h => if b then Pre h ∧ P h else Pre h ∧ ¬ P h) (fun b =>
    match b with
    | true => S₁
    | false => S₂)).mono
    (fun h hp => by classical by_cases hP : P h; exact ⟨true, hp, hP⟩; exact ⟨false, hp, hP⟩)
    (fun _ _ h => h) le_rfl (by simp) le_rfl

/-- Interactive joint recovery. The stack is selected once, before either
    phase runs, and the same candidate satisfies all three relations. -/
noncomputable def program_spec (hSL : StaticOkLeaf4) (hSP : StaticOkPure4) (x y : Hdr4) :
    Spec (program x y) (fun h => h = [])
      (fun ok h => ok = true → pinned4 h ∧ ∃ q ∈ cands4 h, jointOK x y q) ε4 0 0 := by
  refine (commitSpec4 194).bind' fun c0 => ?_
  let found := fun h => ∃ q ∈ cands4 h, jointOK x y q
  refine specCase4 found ?_ ?_
  · refine (trivSpec4 (reductions_noGrind x y c0) (fun h => pinned4 h ∧ found h) ?_).mono
      (fun _ ⟨⟨_,hp,_,_⟩,hf⟩ => ⟨hp,hf⟩) (fun _ _ h _ => h) le_rfl le_rfl le_rfl
    rintro h l ⟨hp,hf⟩
    refine ⟨pinned4_append hp l, ?_⟩
    unfold found at *
    rw [cands4_append hp.1 l]
    exact hf
  · exact (reductions_spec hSL hSP x y c0).mono
      (fun _ ⟨⟨hl,hp,hc,hm⟩,hn⟩ => ⟨hl,hp,⟨hc,hm⟩,fun q hq h => hn ⟨q,hq,h⟩⟩)
      (fun _ _ h h' => by simp [h] at h') le_rfl le_rfl le_rfl

end Packed674.Unified
