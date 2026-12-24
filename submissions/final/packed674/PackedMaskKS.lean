import PackedVariable
namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm.T Lvm.X Lvm6 Lvm6.UnifiedPot
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open Multiproof.TruncatedMerkle (satisfying)
open CombinedCert Lvm.Nb
open scoped NNReal
open Classical
noncomputable section

theorem prob_legacy_load {α : Type} (G : OProg α) (n : ℕ)
    (hG : ∀ H, (G.queries H).length ≤ n) (_hn : n ≤ logCap) :
    prob (fun _ L => BadOff L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 141 := by
  by_cases hn0 : n = 0
  · subst hn0
    cases G with
    | ret x => simp [prob, ind, not_badOff_nil]
    | query q c =>
      exfalso; obtain ⟨H, hH⟩ := exists_consistent []
      exact Nat.not_succ_le_zero _ (hG H)
  · have h1 : (1 : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast (show 1 ≤ n by omega)
    have hP := prob_badPow_le G
    have hL0 := prob_badLoad0_le G
    have hL1 := prob_badLoad1_le G
    have hu1 : prob (fun _ L => BadOff L) G [] ≤
        prob (fun _ L => BadPow L) G [] +
        (prob (fun _ L => BadLoad0 L) G [] + prob (fun _ L => BadLoad1 L) G []) := by
      refine (prob_or_le _ _ G []).trans (add_le_add le_rfl ?_)
      exact prob_or_le _ _ G []
    refine hu1.trans ?_
    refine (add_le_add hP (add_le_add hL0 hL1)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 bot_le)
    rw [one_mul, ← NNReal.coe_le_coe]; push_cast; norm_num

def LoadBudget (off : Log → Prop) : Prop :=
  ∀ (G : OProg (Digest × Proof)) (n : Nat), (∀ H, (G.queries H).length ≤ n) → n ≤ logCap →
    prob (fun _ L => off L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 140

theorem packed_rate : (2 : ℝ≥0)⁻¹ ^ 140 + jointRate [] ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  unfold jointRate
  apply (add_le_add le_rfl (add_le_add mask_initial le_rfl)).trans
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num [fullBadCount, logCap]

theorem variable_ks {off : Log → Prop} (load : LoadBudget off) {f : Log → ℝ≥0} (law : MaskLaw f)
    {R : Digest → Wit → Prop} {V' : Digest → Proof → OProg Bool}
    {E' : Digest → Proof → Log → Option Wit} {qV : ℕ}
    (hqV : ∀ H c π, ((V' c π).queries H).length ≤ qV)
    (hfinal : ∀ L c π, L.length ≤ logCap → ¬ off L → joint f L < 1 →
      (V' c π).runLog L = some true → ∃ w, E' c π L = some w ∧ R c w) :
    KS R V' E' ((2 : ℝ≥0)⁻¹ ^ 128) qV := by
  refine ⟨hqV, fun A Q hA hQ => ?_⟩
  set G : OProg (Digest × Proof) := A.bind fun x => (V' x.1 x.2).bind fun _ => .ret x
  set n := Q + qV
  have hG : ∀ H, (G.queries H).length ≤ n := fun H => by
    rw [OProg.queries_bind, OProg.queries_bind, List.length_append, List.length_append]
    simp only [OProg.queries, List.length_nil, add_zero]
    exact Nat.add_le_add (hA H) (hqV H _ _)
  let Win : (Digest × Proof) → Log → Prop := fun x L =>
    (V' x.1 x.2).runLog L = some true ∧ ¬ ∃ w, E' x.1 x.2 L = some w ∧ R x.1 w
  have hsplit : prob Win G [] ≤ prob (fun _ L => off L) G [] +
      prob (fun x L => ¬ off L ∧ Win x L) G [] := by
    refine (prob_mono (fun x L hw => ?_) G []).trans (prob_or_le _ _ G [])
    by_cases ho : off L
    · exact Or.inl ho
    · exact Or.inr ⟨ho, hw⟩
  have h1 : prob (fun _ L => off L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 140 :=
    load G n hG hQ
  have h2 := variable_bound (joint f) jointRate (fun x L => ¬ off L ∧ Win x L)
    (mask_step law) joint_average
    (fun x L ⟨hno,hacc,hext⟩ hlen => not_lt.mp fun hlt => hext (hfinal L x.1 x.2 hlen hno hlt hacc))
    G n [] (fun H _ => hG H) (by simpa using hQ)
  rw [show joint f [] = 0 by simp [joint,not_fullBad_nil,law.empty,sumT4Opt_nil],zero_add] at h2
  apply (hsplit.trans (add_le_add h1 h2)).trans
  rw [← mul_add]
  simpa only [n,Nat.cast_add] using mul_le_mul_of_nonneg_left packed_rate (zero_le : (0:ℝ≥0) ≤ n)

def MaskExtraction (off : Log → Prop) (terminal : XIR) (f : Log → ℝ≥0) (vk : Digest) : Prop :=
  ∀ L c π, L.length ≤ logCap → ¬ off L → ¬ FullBad L → f L < 1 →
    isS π = true → Cert.isB π = true → V.flagB = true → highGuard π = true →
    (Front.verify vk c π).runLog L = some true →
    ∃ w, Rel (accV succinct vk) c w ∧
      (InDomFinal c π L →
        decodeWit (semXIR (extractorInput c π L).toArray terminal
          (initStFinal (extractorInput c π L))).o.toList = some w)

theorem mask_ks {off : Log → Prop} (load : LoadBudget off) (terminal : XIR) (vk : Digest) {f : Log → ℝ≥0}
    (law : MaskLaw f) (extract : MaskExtraction off terminal f vk) :
    KS (Rel (accV succinct vk)) (Vwith succinct vk)
      (extractor terminal (accV succinct)) ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  refine variable_ks load law ?_ ?_
  · intro H c π
    have h := queries H vk c π
    rw [verifier,VTw.VwithS_eq,VTw.VwithT_eq] at h
    exact h
  intro L c π hl ho hμ hacc
  obtain ⟨hf,ht,hi⟩ := joint_small hμ
  cases hs : isS π
  · obtain ⟨w, hw, hr⟩ := V_W_runLog succinct vk c π hs hacc
    exact ⟨w, by rw [witness_branch _ _ c π L hs, hw], hr⟩
  rw [V_S succinct vk c π hs] at hacc
  cases hb : Cert.isB π
  · rw [inner_unchanged vk c π hb,CombinedWire.VScFinal_notB vk c π hb] at hacc
    exact inner4_branch_extract terminal hl hf hi hs hb hacc
  · unfold succinct at hacc
    rw [ite_eq_left hb] at hacc
    split at hacc
    · next hg =>
      obtain ⟨flag,pos,key,guarded⟩ := hg
      obtain ⟨w,hw,hm⟩ := extract L c π hl ho hf ht hs hb flag guarded (limit_accept L _ _ hacc)
      by_cases hd : InDomFinal c π L
      · refine ⟨w,?_,hw⟩
        rw [extractor,ite_eq_left hs,ite_eq_left hd,
          terminal_den _ _ hs hb pos (lt_of_le_of_lt hd.1 (by unfold outCap; decide))]
        exact hm hd
      · rw [extractor,ite_eq_left hs,ite_eq_right hd,hdrKeyFinal,ite_eq_left hb,key]
        exact search_spec_acc (fun _ _ hp => sFits_accV_final hp) ⟨w,hw⟩
    · simp [OProg.runLog] at hacc

end
end Packed674.Machine
