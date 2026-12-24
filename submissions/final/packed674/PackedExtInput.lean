import PackedExtHigh
import PackedCopy
import Lvm6XFillG

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

-- The two intermediate high tails and the terminal polynomial all start
-- at word boundaries because the variable paths are serialized last.
def highOffset : Fin 3 → Nat | 0 => 7232 | 1 => 12872 | 2 => 17232

def tapeRange (src dst n : Nat) :=
  (List.range n).map (fun i => (false,5+src+i,dst+i))

theorem tapeRange_sem (I : Array Word) (s : St) (hs : X.Inv s.M)
    (src dst n : Nat) (low : regs ≤ dst) (high : dst+n ≤ s.M.size)
    (address : dst+n ≤ 2^64) (source : 5+src+n ≤ 2^64) :
    let t := semXIR I (cpsIR (tapeRange src dst n)) s
    X.Inv t.M ∧ (∀ i < n, rd t.M (dst+i) = I.getD (5+src+i) 0) ∧
      ∀ z, regs ≤ z → (z < dst ∨ dst+n ≤ z) → rd t.M z = rd s.M z := by
  have ok : (tapeRange src dst n).all (cpOK dst (dst+n)) = true := by
    rw [List.all_eq_true]
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    rw [List.mem_range] at hi
    simp only [cpOK,Bool.and_eq_true,decide_eq_true_eq,Bool.not_false,Bool.true_or]
    exact ⟨⟨⟨⟨⟨low,by omega⟩,by omega⟩,address⟩,by omega⟩,trivial⟩
  have nd : ((tapeRange src dst n).map fun e => e.2.2).Nodup := by
    rw [tapeRange,List.map_map]
    exact List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h)
  obtain ⟨out,frame,inv,_⟩ := cpsIR_sem I dst (dst+n) _ s hs high ok nd
  refine ⟨inv,fun i hi => out (false,5+src+i,dst+i) ?_,fun z hz h => frame z hz ?_⟩
  · exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  · rw [tapeRange,List.map_map]
    intro mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    rw [List.mem_range] at hi
    simp only [Function.comp_apply] at h
    omega

end Packed674.Machine
