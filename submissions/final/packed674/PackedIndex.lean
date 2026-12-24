import PackedPipeline

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm.Bip

-- Keep the sorted address table above all polynomial scratch memory.
def logIndex : XIR := .seq dynPLIR (idxIR4TDyn XB.mem6B pLSlot)

theorem index_run (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hInv : Inv s.M)
    (hMem : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size) :
    let I := (extractorInput c π L).toArray
    BoundsOk I (extractorInput c π L).length logIndex s ∧
    SortedT4 (posL π.size) I L
      (fun a => rd (semXIR I logIndex s).M (XB.mem6B + a)) := by
  let I := (extractorInput c π L).toArray
  have hπ7 : π.size + 7 < 2 ^ 64 := by unfold outCap at hp; omega
  have hpL60 : posL π.size ≤ 2^60 := by unfold posL; unfold outCap at hp; omega
  have hI4 : I.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hpB : pLSlot < XB.mem6B := by decide
  obtain ⟨hM0,hz0,_,hPL0⟩ := dynPLIR_sem I s hInv (by omega) hπ7 hI4
  let s0 := semXIR I dynPLIR s
  have hPL : rd s0.M pLSlot = toWord (posL π.size) := by simpa [s0] using hPL0 pLSlot (by decide)
  have hlog := log_le_input c π L
  have hsz : XB.mem6B + L.length + L.length ≤ s0.M.size := by
    unfold s0; rw [hz0]; unfold mpwX at hMem; omega
  obtain ⟨he,hb⟩ := idxIR4TDyn_eq_and_bounds (bX := XB.mem6B) (pLAddr := pLSlot)
    (pL := posL π.size) (by decide) hpB (by decide) hpL60 c π L rfl hq ht s0 hM0 hsz hPL
  refine ⟨⟨boundsOk_of_noLoopT' noLoop_dynPLIR _,hb⟩,?_⟩
  dsimp only [logIndex,semXIR_seq]
  rw [he]
  exact idxIR4T_sorted (by decide) (by decide) hpL60 c π L rfl hq ht s0 hM0 hsz

theorem index_safe : SafeStage logIndex :=
  ⟨⟨wf_dynPLIR,wf_idxIR4TDyn _ _⟩,fun c π L s hp hq ht hs hz =>
    (index_run c π L s hp hq ht hs hz).1⟩

theorem index_static (t : Nat) :
    sizeIR logIndex ≤ 824 ∧ hasOut logIndex = false ∧ cost logIndex t ≤ 2751 + 7600*t := by
  have h := cost_idxIR4TDyn XB.mem6B pLSlot t
  have a := sizeIR_idxIR4TDyn_le XB.mem6B pLSlot
  simp only [logIndex,sizeIR,sizeIR_dynPLIR,hasOut,hasOut_dynPLIR,hasOut_idxIR4TDyn,
    Bool.or_self,cost,cost_dynPLIR]
  refine ⟨?_,trivial,?_⟩ <;> omega
end Packed674.Machine

namespace Packed674.Machine
open RecursionFast Lvm.X Lvm6
open scoped NNReal

-- The last layer is decoded first. Build the sorted log once there.
def indexedIngest (loadRows : Fin 3 → XIR) (i : Fin 3) : XIR :=
  if i = 2 then .seq logIndex (loadRows i) else loadRows i

def indexed (loadRows : Fin 3 → XIR) (finish : XIR) : XIR :=
  pipeline (indexedIngest loadRows) finish

theorem certificate_of_indexed (loadRows : Fin 3 → XIR) (finish : XIR)
    (hi : ∀ i, SafeStage (loadRows i)) (hf : SafeStage finish)
    (ho : ∀ i, hasOut (loadRows i) = false) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (loadRows 0) + sizeIR (loadRows 1) + sizeIR (loadRows 2) + sizeIR finish ≤ 753292)
    (hc : ∀ t, cost (loadRows 0) t + cost (loadRows 1) t + cost (loadRows 2) t + cost finish t ≤
      272981392768776 + 309*t)
    (pot : Digest → Log → ℝ≥0) (law : ∀ vk, TerminalLaw (pot vk))
    (extract : ∀ vk, TerminalExtraction (indexed loadRows finish) (pot vk) vk) :
    CertificateR XB.declared6B (candidate (indexed loadRows finish)) := by
  refine certificate_of_pipeline (indexedIngest loadRows) finish ?_ hf ?_ hout ?_ ?_ pot law extract
  · intro i
    unfold indexedIngest
    split
    · exact index_safe.seq (hi i)
    · exact hi i
  · intro i
    unfold indexedIngest
    split <;> simp only [hasOut,(index_static 0).2.1,ho,Bool.or_self]
  · have := (index_static 0).1
    simp only [indexedIngest,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte,sizeIR]
    omega
  · intro t
    have := (index_static t).2.2
    have h := hc t
    simp only [indexedIngest,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte,cost]
    omega
end Packed674.Machine
