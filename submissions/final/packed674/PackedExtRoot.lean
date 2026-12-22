import PackedExtRead
import PackedCutoff

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Multiproof.TruncatedMerkle
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

def rootOffset : Fin 3 → Nat | 0 => 6224 | 1 => 7296 | 2 => 13704

def readRoot (l : Fin 3) : XIR :=
  cpsIR (tapeRange (rootOffset l/8) (headerAddr l+1) 4)

theorem readRoot_static (l : Fin 3) (t : Nat) :
    SafeStage (readRoot l) ∧ hasOut (readRoot l) = false ∧
    sizeIR (readRoot l) ≤ 88 ∧ cost (readRoot l) t ≤ 88 := by
  refine ⟨⟨wf_cpsIR _,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' (noLoopT_cpsIR _) s⟩,
    hasOut_cpsIR _,(sizeIR_cpsIR _).trans ?_,(cost_cpsIR t _).trans ?_⟩ <;>
    simp only [tapeRange,List.length_map,List.length_range] <;> decide

theorem seed_digest (u : Wire.Cursor) (h : u.k+32 ≤ u.pi.size) :
    Wire.seedRoot u = rdD (u.pi.data.toList.take u.pi.size) u.k := by
  apply Vector.ext
  intro i hi
  have bound : i < (u.pi.extract u.k (u.k+32)).size := by rw [ByteArray.size_extract]; omega
  have r : u.k+i < u.pi.data.size := by rw [ByteArray.size_data]; omega
  simp only [Wire.seedRoot,Vector.getElem_ofFn,getElem!_pos (u.pi.extract u.k (u.k+32)) i bound,
    rdD,Lvm.FS.dg,List.getD_eq_getElem?_getD,List.getElem?_drop,List.getElem?_take,
    show u.k+i < u.pi.size by omega,ite_true,Array.getElem?_toList,
    Array.getElem?_eq_getElem r,Option.getD_some,ByteArray.getElem_eq_getElem_data,
    ByteArray.data_extract,Array.getElem_extract]

theorem readRoot_sem (l : Fin 3) (c : Digest) (u : Wire.Cursor) (L : Log)
    (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (len : u.k+32 ≤ u.pi.size) (off : u.k = rootOffset l) :
    let t := semXIR (crTape c u.pi L) (readRoot l) s
    X.Inv t.M ∧ storedRoot l t.M = Multiproof.TruncatedMerkle.lanes (Wire.seedRoot u) ∧
      ∀ z, regs ≤ z → (z ≤ headerAddr l ∨ headerAddr l+5 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨inv,out,frame⟩ := tapeRange_sem (crTape c u.pi L) s hs (rootOffset l/8) (headerAddr l+1)
    4 (by fin_cases l <;> decide) (le_trans (by fin_cases l <;> decide) hz)
    (by fin_cases l <;> decide) (by fin_cases l <;> decide)
  refine ⟨inv,?_,fun z hz' h => frame z hz' (by omega)⟩
  let t := semXIR (crTape c u.pi L) (readRoot l) s
  have get (i : Nat) (hi : i < 4) : rd t.M (headerAddr l+1+i) =
      (Multiproof.TruncatedMerkle.lanes (Wire.seedRoot u)).getD i 0 := by
    refine (out i hi).trans ?_
    rw [seed_digest u len,← off]
    exact tape_digest (by rw [off]; fin_cases l <;> decide) len le_rfl hi
  have size : (Multiproof.TruncatedMerkle.lanes (Wire.seedRoot u)).length = 4 := by
    rw [Multiproof.TruncatedMerkle.lanes,packBytes_length,Vector.length_toList]
  change storedRoot l t.M = _
  rw [storedRoot,get 0 (by decide),get 1 (by decide),get 2 (by decide),get 3 (by decide)]
  generalize Multiproof.TruncatedMerkle.lanes (Wire.seedRoot u) = xs at *
  match xs with
  | [_,_,_,_] => rfl
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at size

end Packed674.Machine
