import PackedExtInitFrame
import PackedExtTerminal
import PackedExtChain

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 550000

theorem packed_terminal_ok : TerminalOk (terminalProgram chainStage) ∧
    sizeIR (terminalProgram chainStage) ≤ 793000 := by
  obtain ⟨safe,quiet,size,steps⟩ := chainStage_static
  exact terminalProgram_ok _ safe quiet (by omega) (fun t => by have := steps t; omega)

def initStage := XIR.seq logIndex (.seq setLimits chainStage)

theorem initStage_safe : SafeStage initStage :=
  index_safe.seq ((setLimits_static 0).1.seq chainStage_static.1)

theorem index_below (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hInv : X.Inv s.M)
    (hMem : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size)
    (z : Nat) (hr : regs ≤ z) (hz : z < XB.mem6B) (ne : z ≠ pLSlot) :
    rd (semXIR (crTape c π L) logIndex s).M z = rd s.M z := by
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
  obtain ⟨he,_⟩ := idxIR4TDyn_eq_and_bounds (bX := XB.mem6B) (pLAddr := pLSlot)
    (pL := posL π.size) (by decide) hpB (by decide) hpL60 c π L rfl hq ht s0 hM0 hsz hPL
  change rd (semXIR I (idxIR4TDyn XB.mem6B pLSlot) s0).M z = _
  rw [he,idxIR4T_below hr hz (by decide) hpL60 c π L rfl hq ht s0 hM0 hsz]
  exact (hPL0 z hr).trans (ite_eq_right ne)

theorem readers {c : Digest} {π : Proof} {L : Log} {s : St}
    (hp : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hInv : X.Inv s.M)
    (hMem : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size)
    (nonempty : 0 < L.length) (uniq : (L.map Prod.fst).Nodup) :
    let t := semXIR (crTape c π L) setLimits (semXIR (crTape c π L) logIndex s)
    ∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r t.M := by
  let I := (extractorInput c π L).toArray
  let u := semXIR I logIndex s
  have hu : X.Inv u.M := inv_sem I index_safe.wf hInv
  have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; omega
  have hpL60 : posL π.size ≤ 2^60 := by unfold posL; unfold outCap at hp; omega
  have sorted := (index_run c π L s hp hq ht hInv hMem).2
  change SortedT4 (posL π.size) I L (fun i => rd u.M (XB.mem6B+i)) at sorted
  change ∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r (semXIR I setLimits u).M
  generalize hu1 : u = st at sorted hu zu ⊢
  clear hu1
  have zst : XB.mem6B ≤ (semXIR I setLimits st).M.size := by rw [size_sem]; exact zu
  obtain ⟨_,_,pl,sep,fr⟩ := setLimits_run c π L st hp hq ht hu zu
  let r : Reader c π L := ⟨XB.mem6B,pLSlot,posL π.size,L.length-1,
    fun i => rd st.M (XB.mem6B+i),by decide,by decide,by decide,by decide,hpL60,by omega,
    ⟨rfl,hq,ht⟩,sorted,uniq⟩
  refine ⟨r,rfl,fun k => ⟨zst,rfl,rfl,pl,?_,sep nonempty k⟩⟩
  intro i _
  have g : regs ≤ XB.mem6B := by decide
  have p : pLSlot < XB.mem6B := by decide
  exact fr (XB.mem6B+i) (by omega) (by omega) fun j => by
    have low : headerAddr j < XB.mem6B := by fin_cases j <;> decide
    omega

end Packed674.Machine
