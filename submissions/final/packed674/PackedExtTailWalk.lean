import PackedExtStaged

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 7000
set_option maxHeartbeats 1800000

open LeanVM.Parameters
-- #674's walk, with a fixed destination for the last entry instead of an array.
def pinEntry := XIR.blk [.const rXA (toWord (headerAddr 2))]
def lastBody := XIR.seq pinEntry walkBody
def lastPre := XIR.seq (reload pLSlot rP) (.seq (.input rN rP) (.blk [.op .add rP rP cOne]))
def lastWalk := XIR.seq lastPre (.loopT rCW rN ⟨0,1,5⟩ lastBody)

theorem lastBody_wf : WF lastBody := ⟨by simp +decide [pinEntry,WF,rXA],wf_walkBody⟩

theorem lastLoop (I : Array Word) (n : Nat) (pos : Nat → Nat)
    (hpos : ∀ j < n, pos j < 2 ^ 64 ∧ pos (j+1) = pos j + 5 + (ceil8 (I.getD (pos j) 0)).toNat) :
    ∀ (m j : Nat) (s : St), j+m = n → X.Inv s.M → headerAddr 2 < s.M.size →
      rd s.M rP = toWord (pos j) → ∀ i, regs ≤ i →
      rd (iterL (semXIR I lastBody) rCW m s).M i =
        if i = headerAddr 2 ∧ 0 < m then toWord (pos (n-1)) else rd s.M i
  | 0, j, s, _, _, _, _, i, _ => by simp [iterL]
  | m+1, j, s, hj, hM, hsz, hp, i, hi => by
    have hjn : j < n := by omega
    let u := semXIR I pinEntry s
    have inv : X.Inv u.M := inv_sem I lastBody_wf.1 hM
    have hu : rd u.M rP = toWord (pos j) := by
      unfold u pinEntry; simp only [semXIR,runPrims,List.foldl,Prim.run,rd_set_ne (show rXA ≠ rP by decide),hp]
    have hx : rd u.M rXA = toWord (headerAddr 2) := by
      have hh := hM.1
      unfold u pinEntry; simp only [semXIR,runPrims,List.foldl,Prim.run,
        rd_set_self (show rXA < s.M.size from lt_of_lt_of_le (by decide) hh)]
    obtain ⟨h1,_,h3⟩ := walkBody_sem I u inv hu hx (hpos j hjn).1 (by decide)
      (by decide) (by unfold u; rw [size_sem]; exact hsz)
    have hM' : X.Inv (decS rCW (semXIR I lastBody s)).M := inv_of_frame
      (inv_sem I lastBody_wf hM) (size_decS ..) fun i hi => rd_decS (by simp only [rCW]; omega) _
    have hp' : rd (decS rCW (semXIR I lastBody s)).M rP = toWord (pos (j+1)) := by
      rw [rd_decS (by decide),lastBody,semXIR_seq]; exact h1.trans (congrArg toWord (hpos j hjn).2.symm)
    simp only [iterL]
    rw [lastLoop I n pos hpos m (j+1) _ (by omega) hM' (by rw [size_decS,size_sem]; exact hsz) hp' i hi,
      rd_decS (by simp only [rCW,regs] at hi ⊢; omega),lastBody,semXIR_seq]
    change (if _ then _ else rd (semXIR I walkBody u).M i) = _
    rw [h3 i hi,show rd u.M i = rd s.M i from hframe I pinEntry s
      (by simp +decide [pinEntry,Lo,rXA]) i hi]
    by_cases eq : i = headerAddr 2
    · by_cases hm : 0 < m
      · simp only [eq,hm,true_and,ite_true,Nat.zero_lt_succ]
      · have he : j = n-1 := by omega
        simp [eq,hm,he]
    · simp [eq]

end Packed674.Machine
