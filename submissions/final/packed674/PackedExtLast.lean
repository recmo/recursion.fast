import PackedExtPre

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

open LeanVM.Parameters

theorem lastWalk_run (c : Digest) (π : Proof) (L : Log) (pL : Nat) (hs : 5 + (π.size+7)/8 = pL)
    (hpL : pL < 2^64) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : X.Inv s.M) (hsz : headerAddr 2 < s.M.size) (slot : rd s.M pLSlot = toWord pL) :
    let I := (extractorInput c π L).toArray
    BoundsOk I (extractorInput c π L).length lastWalk s ∧
    ∀ i, regs ≤ i → rd (semXIR I lastWalk s).M i =
      if i = headerAddr 2 ∧ 0 < L.length then toWord (posE4 pL L (L.length-1)) else rd s.M i := by
  dsimp only
  set I := (extractorInput c π L).toArray with hI
  have hend := tape_entries_end4 c π L hs
  have h5 : 5 * L.length ≤ entryOff L L.length := by
    have := length_logEntries L
    rwa [entries_length, ← entryOff_length] at this
  have hcnt : (I.getD pL 0).toNat = L.length := by
    rw [hI, getD_toArray, tape_getD_posL4 c π L hs, toNat_toWord (by (clear * - hs ht hend h5; omega))]
  have hpos : ∀ j < L.length, pL + 1 + entryOff L j < 2 ^ 64 ∧
      pL + 1 + entryOff L (j + 1) = pL + 1 + entryOff L j + 5 +
        (ceil8 (I.getD (pL + 1 + entryOff L j) 0)).toNat := fun j hj => by
    have hle := entryOff_le_sum L (j + 1)
    rw [entryOff_succ L hj] at hle ⊢
    have hq' := hq _ (List.getElem_mem hj)
    have hend' : entryOff L (j + 1) ≤ entryOff L L.length := by
      rw [entryOff_length]; exact entryOff_le_sum L (j + 1)
    rw [entryOff_succ L hj] at hend'
    rw [hI, getD_toArray, tape_entry4 c π L hs hj, toNat_ceil8 hq']
    simp only [qWords] at hend' ⊢
    (clear * - hs ht hend hj hq' hend'; omega)
  let u := semXIR I lastPre s
  obtain ⟨hp,hn⟩ := lastPre_sem I s hM pL hpL slot
  have hu : X.Inv u.M := inv_sem I lastPre_wf.1 hM
  have hc : rCW < u.M.size := lt_of_lt_of_le (by decide) hu.1
  have hE : X.Inv (entryT rCW rN u.M) := inv_of_frame hu (size_entryT ..)
    fun i hi => entryT_frame _ (by simp only [rCW]; omega)
  have hEp : rd (entryT rCW rN u.M) rP = toWord (posE4 pL L 0) := by
    rw [entryT_frame _ (by decide)]; exact hp
  have hEs : headerAddr 2 < (entryT rCW rN u.M).size := by
    unfold u; rw [size_entryT,size_sem]; exact hsz
  refine ⟨⟨boundsOk_of_noLoopT' lastPre_wf.2.2 _,?_,fun _ _ =>
    boundsOk_of_noLoopT' (by simp [lastBody,pinEntry,walkBody,NoLoopT]) _⟩,?_⟩
  · rw [rd_entryT hc,hn]
    simpa [Aff.eval,hI] using tape_count_le4 c π L hs ht
  · intro i hi
    have e : semXIR I lastWalk s = iterL (semXIR I lastBody) rCW L.length
        ⟨entryT rCW rN u.M,u.o⟩ := by
      rw [lastWalk,semXIR_seq,semXIR,rd_entryT hc,hn,hcnt]
    rw [e,lastLoop I L.length (posE4 pL L) hpos L.length 0 ⟨entryT rCW rN u.M,u.o⟩ (Nat.zero_add _) hE hEs hEp i hi]
    have fr : rd (entryT rCW rN u.M) i = rd s.M i := (entryT_frame _ (by simp only [rCW,regs] at hi ⊢; omega)).trans (hframe I lastPre s lastPre_wf.2.1 i hi)
    simp only [fr]

end Packed674.Machine
