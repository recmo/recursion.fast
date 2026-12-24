import JointXBudget
import JointSecurity

/- Adapted from PackedMachine. The terminal program remains an explicit
   parameter. In-domain extraction uses the exact machine denotation,
   even on malformed inputs. No answer is inferred from packet signatures. -/
namespace Packed674.JointInner.View
open Packed674.Machine
open Lvm6 Lvm6.CombinedCert
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open Lvm6.Inner4Ary.XDesc (decInner4 decOk4_main sizeIR_decInner4_le)
open scoped NNReal ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable (terminal : XIR)

def machine : XProg := toProg XB.mem6B mpwX (program terminal decoder)

theorem program_size (ht : sizeIR terminal ≤ 610000) :
    (machine terminal).body.size ≤ progCap := by
  have hi := decoder_size
  have hp := sizeIR_parseFinalIR
  have hw := sizeIR_wIR
  have hinit : blkSteps initPs.length ≤ 10 := by decide
  simp only [machine,toProg,size_compile,program,sizeIR,progCap]
  omega

/-- Executable counterpart of the original out-of-domain search. -/
def fallback (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if isS π && tag π then
    match parse π with
    | none => none
    | some p => extractor terminal (accV succinct) c (if c = p.a then p.left else p.right) L
  else extractor terminal (accV succinct) c π L

theorem fallback_eq : fallback terminal = combinedE terminal := by
  funext c π L
  unfold fallback combinedE extract
  rfl

def E (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if InDomFinal c π L then Eden XB.mem6B mpwX (program terminal decoder) c π L
  else if isS π && Cert.isB π then extractor terminal (accV dispatch) c π L
  else fallback terminal c π L

variable (ok : TerminalOk terminal)
include ok in
theorem fuel_bound (t : ℕ) :
    XB.mem6B + mpwX * t + Lvm.X.cost (program terminal decoder) t + 8 ≤ XB.fuel6B t := by
  have hB := ok.cost t
  have h4 := decoder_ok.cost t
  have hp := cost_parseFinalIR t
  have hw := cost_wIR t
  have h48 : (2 : ℕ) ^ 48 - 2 ^ 36 - 1000 = 281406257232920 := by norm_num
  rw [h48] at hB h4
  simp only [program, Lvm.X.cost, hw, XB.mem6B, mpwX, XB.fuel6B]
  generalize Lvm.X.cost parseFinalIR t = cp at hp ⊢
  generalize Lvm.X.cost terminal t = cB at hB ⊢
  generalize Lvm.X.cost decoder t = c4 at h4 ⊢
  omega

include ok in
theorem halts (c : Digest) (π : Proof) (L : Log)
    (hπ : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ∃ o, (machine terminal).run (extractorInput c π L) (XB.fuel6B (extractorInput c π L).length) = some o ∧
      o.length ≤ outCap := by
  have hπ64 : π.size < 2 ^ 64 := lt_of_le_of_lt hπ (by unfold outCap; decide)
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; decide
  have hwf := wf_program ok.wf decoder_ok.wf
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have hsz0 : (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M.size =
      XB.mem6B + mpwX * (extractorInput c π L).length := size_initSt _
  have ho0 : (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).o = #[] := initSt_o _
  generalize hs0 : initSt (XB.mem6B + mpwX * (extractorInput c π L).length) = s0 at h0 hsz0 ho0
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hlen : (π.size + 7) / 8 + 6 ≤ (extractorInput c π L).length := tape_length c π L
  have h1 : Inv (semXIR (extractorInput c π L).toArray parseFinalIR s0).M := inv_sem _ wf_parseFinalIR h0
  have hsz1 : (semXIR (extractorInput c π L).toArray parseFinalIR s0).M.size =
      XB.mem6B + mpwX * (extractorInput c π L).length := (size_sem ..).trans hsz0
  have ho1 : (semXIR (extractorInput c π L).toArray parseFinalIR s0).o = #[] :=
    (parseFinalIR_o _ s0).trans ho0
  obtain ⟨hfK, hfB, hfSz⟩ := parseFinalIR_flags c π L hπ64 s0 h0
  generalize hs1 : semXIR (extractorInput c π L).toArray parseFinalIR s0 = s1 at h1 hsz1 ho1 hfK hfB hfSz
  have hB : BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length
      (program terminal decoder) s0 := by
    rw [program, boundsOk_seq]
    refine ⟨boundsOk_of_noLoopT' noLoopT_parseFinalIR _, ?_⟩
    rw [hs1, boundsOk_ite]
    by_cases hk : rd s1.M rIsK = 0
    · rw [ite_eq_left hk]
      exact boundsOk_of_safe (safe_wIR hπ64 h4 (by omega)) wf_wIR s1 h1
    · rw [ite_eq_right hk, boundsOk_ite]
      by_cases hb : rd s1.M rIsB = 0
      · rw [ite_eq_left hb]
        exact decoder_ok.bounds c π L s1 hπ64 hq ht h1 (le_of_eq hsz1.symm)
      · rw [ite_eq_right hb]
        exact ok.bounds c π L s1 hπ hq ht h1 (le_of_eq hsz1.symm)
  have hrun := run_toProg (mem := XB.mem6B) (mpw := mpwX)
    (P := program terminal decoder)
    (input := extractorInput c π L) (f := XB.fuel6B (extractorInput c π L).length)
    hreg hwf (by rw [hs0]; exact hB) (fuel_bound terminal ok (extractorInput c π L).length)
  rw [hs0] at hrun
  refine ⟨_, hrun, ?_⟩
  by_cases hk : rd s1.M rIsK = 0
  · have e : semXIR (extractorInput c π L).toArray (program terminal decoder) s0 =
        semXIR (extractorInput c π L).toArray wIR s1 := by
      rw [program, semXIR_seq, hs1, semXIR_ite, ite_eq_left hk]
    have hw : (ceil8 ((extractorInput c π L).toArray.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 hπ64]
    have hl := congrArg List.length ((congrArg (fun s' : St => s'.o.toList) e).trans
      (wIR_sem _ s1 h1 (by rw [hw]; omega)))
    simp only [ho1, hw, Array.toList_empty, List.nil_append, List.length_map, List.length_range] at hl
    rw [hl]; unfold outCap at hπ ⊢; omega
  · by_cases hb : rd s1.M rIsB = 0
    · have e : semXIR (extractorInput c π L).toArray (program terminal decoder) s0 =
          semXIR (extractorInput c π L).toArray decoder s1 := by
        rw [program, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_left hb]
      have ho := outs_le (I := (extractorInput c π L).toArray) (extractorInput c π L).length decoder s1
        decoder_ok.wf h1 (decoder_ok.bounds c π L s1 hπ64 hq ht h1 (le_of_eq hsz1.symm))
      rw [ho1, ← e] at ho
      simp only [Array.size_empty, Nat.zero_add] at ho
      rw [Array.length_toList]
      exact ho.trans (decoder_ok.outs (extractorInput c π L).length)
    · have e : semXIR (extractorInput c π L).toArray (program terminal decoder) s0 =
          semXIR (extractorInput c π L).toArray terminal s1 := by
        rw [program, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_right hb]
      have ho := outs_le (I := (extractorInput c π L).toArray) (extractorInput c π L).length
        terminal s1 ok.wf h1
        (ok.bounds c π L s1 hπ hq ht h1 (le_of_eq hsz1.symm))
      rw [ho1, ← e] at ho
      simp only [Array.size_empty, Nat.zero_add] at ho
      rw [Array.length_toList]
      exact ho.trans (ok.outs (extractorInput c π L).length)

theorem witness_den (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64) (hW : isS π = false) :
    Eden XB.mem6B mpwX (program terminal decoder) c π L = RecursionFast.WitnessSending.decode π := by
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; decide
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have ho0 : (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).o = #[] := initSt_o _
  rw [Eden, den]
  generalize initSt (XB.mem6B + mpwX * (extractorInput c π L).length) = s0 at h0 ho0
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hw : (ceil8 ((extractorInput c π L).toArray.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 hπ]
  have h1 : Inv (semXIR (extractorInput c π L).toArray parseFinalIR s0).M := inv_sem _ wf_parseFinalIR h0
  have ho1 : (semXIR (extractorInput c π L).toArray parseFinalIR s0).o = #[] :=
    (parseFinalIR_o _ s0).trans ho0
  have hfK := (parseFinalIR_flags c π L hπ s0 h0).1
  rw [program, semXIR_seq, semXIR_ite]
  generalize semXIR (extractorInput c π L).toArray parseFinalIR s0 = s1 at h1 ho1 hfK
  have hk0 : rd s1.M rIsK = 0 := by
    by_contra hne
    have hs := hfK.mp hne
    rw [hW] at hs; cases hs
  rw [ite_eq_left hk0, wIR_sem _ s1 h1 (by rw [hw]; omega), ho1, hw, WitnessSending.decode]
  congr 1
  refine List.ext_getElem (by
    simp only [List.nil_append, List.length_map, List.length_range, packBytes_length]
    rw [WitnessSending.size_eq_length]) fun j _ h2 => ?_
  simp only [List.nil_append, List.getElem_map, List.getElem_range, getD_toArray]
  exact tape_getD_proof c π L (by rwa [packBytes_length, ← WitnessSending.size_eq_length] at h2)

include ok in
theorem computes : Computes (machine terminal) (E terminal) XB.fuel6B := by
  intro c π L h1 h2 h3
  obtain ⟨o, ho, hl⟩ := halts terminal ok c π L h1 h2 h3
  have hwf := wf_program ok.wf decoder_ok.wf
  refine ⟨o, ho, hl, ?_⟩
  have hd := den_of_run (by simp only [regs, XB.mem6B]; decide) hwf ho
  rw [E,ite_eq_left ⟨h1,h2,h3⟩,Eden,← hd]

end Packed674.JointInner.View
