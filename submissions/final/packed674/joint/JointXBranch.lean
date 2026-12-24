import JointXBudget
import JointXSelectSem

/- Gate lemmas from PackedInner, specialized here so that the component
   decoder can start after a length test and a statement selection. -/
namespace Packed674.JointInner.View
open Packed674.Machine
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
open Lvm6 Lvm6.CombinedCert
open Lvm6.UnifiedPot (not_fullBad4_of_not_fullBad)
open Lvm6.CombinedWire (VScFinal_notB)
-- Adapted from #674 CombinedCert for the packed parent and extractor.
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Inner4Ary (VInner4Fast guardGate4 modeHdrLen4 VInner4Fast_guardGate_accept
  magicInner4 hdrOkWith4 hdrLen4 walk4 stepItem4 repStep4 drawStep4 rdStep4 posRest4
  openN4W climbN4W absorbCapChunks4 capChunkCount4 capChunkRoots4 NS4 NV4 Lev4 Item4 NStep4
  AllLeavesFalse)
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1 tiPure4Of tiLeaf4Of layLeaf4 layPure4
  guardInner4All guardInner4All_ok tiPure4Of_ok)
open Lvm6.Inner4Ary.Rel (Inner4ModeWitness)
open Lvm6.Inner4Ary.Phases (FInner4)
open Lvm6.Inner4Ary.Whir4Ext (fLeaf4Concrete fPure4Concrete μI_inner4 μI_inner4_extract_rich)
open Lvm6.Inner4Ary.Node (FInner4Concrete VInner4Acc ksRegAffInner4B inner4B34Obligations)
open Lvm6.Inner4Ary.XDesc (decInner4 decInner4_sem)
open scoped NNReal ENNReal
private theorem allLeavesFalse_absorbCapChunks4' (π : ByteArray) :
    ∀ (rem : ℕ) (st : Digest) (off : ℕ) (k : Digest → ℕ → OProg Bool),
      (∀ s o, AllLeavesFalse (k s o)) → AllLeavesFalse (absorbCapChunks4 π rem st off k)
  | 0, st, off, k, hk => hk st off
  | rem + 1, st, off, k, hk => by
    unfold absorbCapChunks4; dsimp only; split
    · exact .ret
    · exact .query _ _ fun a => allLeavesFalse_absorbCapChunks4' π rem a (off + 32 * capChunkRoots4) k hk

private theorem allLeavesFalse_climbN4W' (π : ByteArray) :
    ∀ (rem : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool),
      (∀ d' o, AllLeavesFalse (k d' o)) → AllLeavesFalse (climbN4W π rem d q off k)
  | 0, d, _, off, k, hk => hk d off
  | rem + 1, d, q, off, k, hk => by
    unfold climbN4W; split
    · exact .ret
    · exact .query _ _ fun a => allLeavesFalse_climbN4W' π rem a (q / 4) (off + 96) k hk

private theorem allLeavesFalse_openN4W' (π : ByteArray) (co ht lv lb : ℕ) :
    ∀ (ps : List ℕ) (off : ℕ) (k : ℕ → List ℕ → OProg Bool),
      (∀ o os, AllLeavesFalse (k o os)) → AllLeavesFalse (openN4W π co ht lv lb ps off k)
  | [], off, k, hk => hk off []
  | p :: ps, off, k, hk => by
    unfold openN4W; split
    · exact .ret
    · exact .query _ _ fun d₀ =>
        allLeavesFalse_climbN4W' π ((ht - lv) / 2) d₀ (p % 2 ^ ht) (off + lb) _ fun top off' => by
          split
          · exact allLeavesFalse_openN4W' π co ht lv lb ps off' _ fun off'' os => hk off'' (off :: os)
          · exact .ret

private theorem allLeavesFalse_posRest4' (π : ByteArray) (ht : ℕ) :
    ∀ (cs : List ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (posRest4 π ht cs ns k)
  | [], ns, k, hk => hk ns
  | c :: cs, ns, k, hk => by
    unfold posRest4; split
    · exact .query _ _ fun a => allLeavesFalse_posRest4' π ht cs _ k hk
    · exact .ret

private theorem allLeavesFalse_rdStep4' (π : ByteArray) (w : ℕ) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse (k ns')) :
    AllLeavesFalse (rdStep4 π w ns k) := by
  unfold rdStep4; split; exact .ret; exact hk _

private theorem allLeavesFalse_drawStep4' (chk : ℕ → Bool) (upd : List ℕ → ℕ → List ℕ) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse (k ns')) :
    AllLeavesFalse (drawStep4 chk upd ns k) := by
  unfold drawStep4; split
  · exact .query _ _ fun a => by dsimp only; split; exact hk _; exact .ret
  · exact .ret

private theorem allLeavesFalse_repStep4' (f : NStep4)
    (hf : ∀ ns k, (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (f ns k)) :
    ∀ (m : ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (repStep4 f m ns k)
  | 0, ns, _k, hk => hk ns
  | m + 1, ns, k, hk => hf ns _ fun ns' => allLeavesFalse_repStep4' f hf m ns' k hk

private theorem allLeavesFalse_stepItem4' (π : ByteArray) (L : List Lev4) (it : Item4) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse (k ns')) :
    AllLeavesFalse (stepItem4 π L it ns k) := by
  cases it with
  | E m => exact allLeavesFalse_repStep4' _ (allLeavesFalse_rdStep4' π 16) m ns k hk
  | K m => exact allLeavesFalse_repStep4' _ (allLeavesFalse_rdStep4' π 8) m ns k hk
  | cap4 i =>
    unfold stepItem4; dsimp only; split
    · exact .ret
    · exact allLeavesFalse_absorbCapChunks4' π capChunkCount4 ns.st ns.off _ fun _ _ => hk _
  | G g =>
    exact allLeavesFalse_rdStep4' π 8 ns _ fun ns' => allLeavesFalse_drawStep4' (Lvm6.V.pw g) Lvm6.V.keepPs ns' k hk
  | D m => exact allLeavesFalse_repStep4' _ (allLeavesFalse_drawStep4' Lvm6.V.tt Lvm6.V.keepPs) m ns k hk
  | B => exact allLeavesFalse_drawStep4' Lvm6.V.tt Lvm6.V.keepPs ns k hk
  | pos i g =>
    unfold stepItem4; dsimp only
    exact allLeavesFalse_rdStep4' π 8 _ _ fun ns' =>
      allLeavesFalse_drawStep4' (Lvm6.V.pw g) _ ns' _ fun ns'' => allLeavesFalse_posRest4' π _ _ ns'' k hk
  | open4 i =>
    unfold stepItem4; dsimp only
    cases ns.caps[i]? with
    | none => exact .ret
    | some c =>
      rcases c with ⟨co, ht, lv, lb⟩; dsimp only; split
      · exact allLeavesFalse_openN4W' π co ht lv lb ns.ps ns.off _ fun _ _ => hk _
      · exact .ret

private theorem allLeavesFalse_walk4' (π : ByteArray) (L : List Lev4) :
    ∀ (s : List Item4) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (walk4 π L s ns k)
  | [], ns, _k, hk => hk ns
  | it :: r, ns, k, hk =>
    allLeavesFalse_stepItem4' π L it ns _ fun ns' => allLeavesFalse_walk4' π L r ns' k hk

private theorem ksRegAffInner4B_of_accept_final {vk c : Digest} {π : Proof} {L : Log}
    (h : (VInner4Fast (guardGate4 FInner4Concrete) vk c π).runLog L = some true) :
    ksRegAffInner4B = true := by
  by_contra hf
  have hfalse : ksRegAffInner4B = false := Bool.eq_false_iff.mpr hf
  have hleaf : AllLeavesFalse (VInner4Fast (guardGate4 FInner4Concrete) vk c π) := by
    unfold VInner4Fast; dsimp only
    by_cases h16 : π.size < 16
    · simp only [h16, ↓reduceIte]; exact .ret
    · simp only [h16, ↓reduceIte]
      set hlen := if (Lvm.u64At π 8 == 0) = true then hdrLen4 43 else hdrLen4 44
      by_cases hsz : π.size < hlen
      · simp only [hsz, ↓reduceIte]; exact .ret
      · simp only [hsz, ↓reduceIte]
        cases hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 hlen)
        · simp only [Bool.not_false, ↓reduceIte]; exact .ret
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine .query _ _ fun _ => .query _ _ fun _ => ?_
          have hfin : ∀ ns' : NS4, AllLeavesFalse (.ret (guardGate4 FInner4Concrete π ns'.acc && decide (π.size ≤ ns'.off))) :=
            fun ns' => by simp only [guardGate4, FInner4Concrete, hfalse, Bool.false_and, Bool.and_false]; exact .ret
          by_cases hb0 : (Lvm.u64At π 8 == 0) = true
          · simp only [ite_eq_left hb0]; exact allLeavesFalse_walk4' π _ _ _ _ hfin
          · simp only [ite_eq_right hb0]
            by_cases hb12 : (Lvm.u64At π 8 == 1 || Lvm.u64At π 8 == 2) = true
            · simp only [ite_eq_left hb12]; exact allLeavesFalse_walk4' π _ _ _ _ hfin
            · simp only [ite_eq_right hb12]; exact .ret
  exact hleaf.runLog_ne_true h

theorem branch {vk c : Digest} {π : Proof} {L : Log}
    (hfb : ¬ FullBad L) (hμ4 : μI_inner4 L < 1)
    (hacc : (VInner4Fast (guardGate4 FInner4Concrete) vk c π).runLog L = some true)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hs : Inv s.M) (ho : s.o = #[])
    (hm : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size) :
    (π.size ≠ 225256 ∧ π.size ≠ 166408) ∧
    ∃ w, decodeWit (semXIR (extractorInput c π L).toArray decInner4 s).o.toList = some w ∧
      Rel (accV succinct vk) c w := by
  have hKs : ksRegAffInner4B = true := ksRegAffInner4B_of_accept_final hacc
  have hGateEq : guardGate4 FInner4Concrete = guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete) := by
    funext π' acc; simp [guardGate4, FInner4Concrete, hKs]
  have hacc' : (VInner4Fast (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) vk c π).runLog L = some true := by
    have h := hacc
    rwa [hGateEq] at h
  obtain ⟨h16, hszHdr, hhdr, hbMode, hGuard⟩ := VInner4Fast_guardGate_accept hacc'
  have hfb4 := not_fullBad4_of_not_fullBad hfb
  obtain ⟨-, -, -, -, nsFin, hEv, hExt, hRG, hW⟩ := μI_inner4_extract_rich hfb4 hμ4 hacc'
  have sz := (Lvm6.Inner4Ary.XSpec.walkHist4_align hbMode h16 hszHdr rfl hW).1
  refine ⟨by rw [sz]; split <;> decide,?_⟩
  exact decInner4_sem (accV_succinct_of_VInner4Acc vk) hGuard hKs hbMode rfl h16 hszHdr hhdr
    hExt hRG hW hfb hq ht s hs ho hm

theorem projection (r : Bool) {vk c : Digest} {π : Proof} {L : Log}
    (hfb : ¬ FullBad L) (hμ4 : μI_inner4 L < 1)
    (hacc : (inner vk c (Front.component r π)).runLog L = some true)
    (sz : π.size = 225256) (hd : InDomFinal c π L)
    (s : St) (hs : Inv s.M) (ho : s.o = #[])
    (hm : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size) :
    ∃ w, decodeWit (semXIR (extractorInput c π L).toArray (lift r decInner4) s).o.toList = some w ∧
      Rel (accV succinct vk) c w := by
  have short : (extractorInput c (Front.component r π) L).length ≤ (extractorInput c π L).length :=
    Nat.le.intro (tape_delta r c L sz)
  rw [sem (tape_matches r c L sz hd.2.2) _ ready_inner s hs.1]
  exact (branch hfb hμ4 hacc hd.2.1 (short.trans hd.2.2) s hs ho
      ((Nat.add_le_add_left (Nat.mul_le_mul_left _ short) _).trans hm)).2

end Packed674.JointInner.View
