import UnifiedSecurity
import JointXDecode

namespace Packed674.Unified.Machine
open Packed674.Machine
open Lvm6 Lvm6.CombinedCert
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open Lvm6.Inner4Ary.XDesc (decInner4 decOk4_main sizeIR_decInner4_le)
open scoped NNReal ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable (terminal : XIR)
attribute [local irreducible] combined JointInner.View.decoder semXIR initStFinal checkLength decoder

theorem witness_den (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64) (hW : isS π = false) :
    Eden XB.mem6B mpwX (Packed674.Machine.program terminal combined) c π L = RecursionFast.WitnessSending.decode π := by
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
  rw [Packed674.Machine.program, semXIR_seq, semXIR_ite]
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

/-- The extra guard is the only program executed before the legacy decoder.
    Its temporary registers need not retain their initial values. -/
theorem legacy_den {vk c : Digest} {π : Proof} {L : Log} (hd : InDomFinal c π L)
    (hs : isS π = true) (hb : Cert.isB π = false) (pos : 0 < π.size)
    (accept : ∀ s : St, Inv s.M → s.o = #[] →
      XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size →
      π.size ≠ 166408 ∧
      ∃ w, decodeWit (semXIR (extractorInput c π L).toArray JointInner.View.decoder s).o.toList =
        some w ∧ Rel (accV succinct vk) c w) :
    ∃ w, Eden XB.mem6B mpwX (Packed674.Machine.program terminal combined) c π L = some w ∧
      Rel (accV succinct vk) c w := by
  have small : π.size < 2^64 := lt_of_le_of_lt hd.1 (by unfold outCap; decide)
  let inp := extractorInput c π L
  let s := initStFinal inp
  have inv : Inv s.M := initStFinal_inv inp
  let z := semXIR inp.toArray checkLength s
  have mem : z.M.size = XB.mem6B + mpwX * inp.length := (size_sem ..).trans (initStFinal_size inp)
  have empty : z.o = #[] := (sem_o inp.toArray checkLength s (by unfold checkLength; decide)).trans (initStFinal_o inp)
  obtain ⟨ne,w,hw,hr⟩ := accept z (inv_sem _ check_wf inv) empty mem.symm.le
  have zero := not_ne_iff.mp (mt (check_sem c π L s inv small).mp ne)
  refine ⟨w,?_,hr⟩
  rw [inner_den terminal combined hs hb pos small,combined,semXIR_seq,semXIR_ite,ite_eq_left zero]
  unfold z s inp at hw
  exact hw

end Packed674.Unified.Machine
