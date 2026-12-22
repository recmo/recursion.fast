import PackedInner

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm.T Lvm.X Lvm6 Lvm6.UnifiedPot
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open Multiproof.TruncatedMerkle (satisfying)
open CombinedCert Lvm.Nb
open scoped NNReal
open Classical
noncomputable section

def clean (f : Log → ℝ≥0) (L : Log) : ℝ≥0 := if FullBad L then 0 else f L

-- A terminal potential may spend the entire 1895 units precisely when
-- this query cannot introduce an inner node for any oracle answer.
def Quiet (L : Log) (q : ByteArray) : Prop :=
  ∀ a I, ¬ IsNode4 (L ++ [(q,a)]) L.length I

structure TerminalLaw (f : Log → ℝ≥0) : Prop where
  empty : f [] = 0
  step : ∀ L q, L.length < logCap → ¬ FullBad L → f L < 1 → q ∉ L.map Prod.fst →
    ∑ a : Digest, clean f (L ++ [(q,a)]) ≤
      (f L + if Quiet L q then ε4_nn else 0) * 2^256

def joint (f : Log → ℝ≥0) (L : Log) : ℝ≥0 :=
  if FullBad L then 1 else f L + sumT4Opt L

theorem joint_small {f : Log → ℝ≥0} {L : Log} (h : joint f L < 1) :
    ¬ FullBad L ∧ f L < 1 ∧ μI_inner4 L < 1 := by
  unfold joint at h
  split at h
  · exact absurd h (lt_irrefl _)
  next hf =>
    refine ⟨hf,lt_of_le_of_lt le_self_add h,?_⟩
    unfold μI_inner4
    rw [ite_eq_right (not_fullBad4_of_not_fullBad hf)]
    exact lt_of_le_of_lt le_add_self h

theorem joint_step {f : Log → ℝ≥0} (law : TerminalLaw f) (L : Log) (q : ByteArray)
    (hl : L.length < logCap) (h : joint f L < 1) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, joint f (L ++ [(q,a)]) ≤
      (joint f L + (ε4_nn + (fullBadCount : ℝ≥0) / 2^256)) * 2^256 := by
  obtain ⟨hf,ht,_⟩ := joint_small h
  have hb : (∑ a : Digest, if FullBad (L ++ [(q,a)]) then (1 : ℝ≥0) else 0) ≤
      (fullBadCount : ℝ≥0) := by
    rw [Finset.sum_boole]
    exact_mod_cast full_bad_step_frac hf hq hl
  have hi : ∑ a : Digest, clean sumT4Opt (L ++ [(q,a)]) ≤
      (sumT4Opt L + if Quiet L q then 0 else ε4_nn) * 2^256 := by
    split
    · next hu =>
      rw [add_zero]
      calc
        _ ≤ ∑ _ : Digest, sumT4Opt L := by
          refine Finset.sum_le_sum fun a _ => ?_
          unfold clean
          split
          · exact zero_le
          next ha => exact sumT4Opt_le_of_no_new hf ha hq (hu a)
        _ = _ := by
          rw [Finset.sum_const,Finset.card_univ,fintype_card_digest,nsmul_eq_mul,
            Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    · exact sumT4Opt_step L q hf hq
  have eq : ∀ M, joint f M = (if FullBad M then 1 else 0) + clean f M + clean sumT4Opt M := by
    intro M; unfold joint clean; split <;> simp
  simp_rw [eq (L ++ _)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine (add_le_add (add_le_add hb (law.step L q hl hf ht hq)) hi).trans ?_
  simp only [joint,ite_eq_right hf,add_mul,div_mul_cancel₀ _ (by norm_num : (2 : ℝ≥0)^256 ≠ 0)]
  split <;> exact le_of_eq (by ring)

-- Adapted from #674 ks_of_unified with the WHIR potential removed.
theorem joint_ks {f : Log → ℝ≥0} (law : TerminalLaw f)
    {R : Digest → Wit → Prop} {V' : Digest → Proof → OProg Bool}
    {E' : Digest → Proof → Log → Option Wit} {qV : ℕ}
    (hqV : ∀ H c π, ((V' c π).queries H).length ≤ qV)
    (hfinal : ∀ L c π, L.length ≤ logCap → ¬ BadOff L → joint f L < 1 →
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
  have hsplit : prob Win G [] ≤ prob (fun _ L => BadOff L) G [] +
      prob (fun x L => ¬ BadOff L ∧ Win x L) G [] := by
    refine (prob_mono (fun x L hw => ?_) G []).trans (prob_or_le _ _ G [])
    by_cases ho : BadOff L
    · exact Or.inl ho
    · exact Or.inr ⟨ho, hw⟩
  have h1 : prob (fun _ L => BadOff L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 :=
    prob_badOff_le G n hG hQ
  let kDummy : KState R (fun _ _ => .ret false) (fun _ _ _ => none) ((ε4_nn + (fullBadCount : ℝ≥0) / 2^256)) :=
    { μ := joint f
      empty := by simp [joint, not_fullBad_nil, law.empty, sumT4Opt_nil]
      step := fun L q hl hμ hq => joint_step law L q hl hμ hq
      final := fun _ _ _ _ _ h => by simp [OProg.runLog] at h }
  have h2 : prob (fun x L => ¬ BadOff L ∧ Win x L) G [] ≤ (n : ℝ≥0) * (ε4_nn + (fullBadCount : ℝ≥0) / 2^256) :=
    PaperTheorem.prob_le_of_pot kDummy (fun x L => ¬ BadOff L ∧ Win x L)
      (fun x L ⟨hno, hacc, hext⟩ hlen => not_lt.mp fun hlt => hext (hfinal L x.1 x.2 hlen hno hlt hacc))
      G n hG hQ
  calc prob Win G []
      ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 + (n : ℝ≥0) * (ε4_nn + (fullBadCount : ℝ≥0) / 2^256) := hsplit.trans (add_le_add h1 h2)
    _ ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 + (n : ℝ≥0) * (2047 * (2 : ℝ≥0)⁻¹ ^ 139) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ε4_plus_fullBad_le zero_le)
    _ = ((Q : ℝ≥0) + (qV : ℝ≥0)) * (2 : ℝ≥0)⁻¹ ^ 128 := by
        have h2048 : (2 : ℝ≥0)⁻¹ ^ 139 + 2047 * (2 : ℝ≥0)⁻¹ ^ 139 = (2 : ℝ≥0)⁻¹ ^ 128 := by
          rw [← NNReal.coe_inj]; push_cast; norm_num
        rw [← mul_add, h2048]; simp [n]

def TerminalExtraction (terminal : XIR) (f : Log → ℝ≥0) (vk : Digest) : Prop :=
  ∀ L c π, L.length ≤ logCap → ¬ BadOff L → ¬ FullBad L → f L < 1 →
    isS π = true → Cert.isB π = true → V.flagB = true →
    (Front.verify vk c π).runLog L = some true →
    ∃ w, Rel (accV succinct vk) c w ∧
      (InDomFinal c π L →
        decodeWit (semXIR (extractorInput c π L).toArray terminal
          (initStFinal (extractorInput c π L))).o.toList = some w)

theorem packed_ks (terminal : XIR) (vk : Digest) {f : Log → ℝ≥0}
    (law : TerminalLaw f) (extract : TerminalExtraction terminal f vk) :
    KS (Rel (accV succinct vk)) (Vwith succinct vk)
      (extractor terminal (accV succinct)) ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  refine joint_ks law ?_ ?_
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
      obtain ⟨w,hw,hm⟩ := extract L c π hl ho hf ht hs hb flag (limit_accept L _ _ hacc)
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
