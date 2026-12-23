import UnifiedSelect
import UnifiedDecode

namespace Packed674.Unified.Machine
open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem select_preserves (I : Array Word) (s : St) (q : Stack) (hs : Inv s.M)
    (stored : Stores s q) :
    let t := semXIR I selectA s
    Inv t.M ∧ t.o = s.o ∧ t.M.size = s.M.size ∧ Stores t q := by
  refine ⟨inv_sem I (by simp +decide [selectA,readAt,WF,rA] : WF selectA) hs,sem_o _ _ _ (by decide),size_sem ..,?_⟩
  intro m hm r hr
  have high : regs ≤ source m + r := by simp only [source,columns,regs]; omega
  rw [← stored m hm r hr]
  generalize source m + r = a at high ⊢
  simp only [regs] at high
  simp (disch := omega) only [selectA,readAt,rA,semXIR,runPrims,List.foldl,Prim.run,rd_set_ne]

theorem tape_header (c : Digest) (π : Proof) (L : Log) (o : ℕ)
    (align : o % 8 = 0) (size : o + 32 ≤ π.size) :
    (List.range 4).map (fun i => (extractorInput c π L).toArray.getD (5 + o / 8 + i) 0) =
      packBytes (readDigestAt π o).toList := by
  have digest : rdD (π.data.toList.take π.size) o = readDigestAt π o := by
    apply Vector.ext
    intro i hi
    simp only [rdD,FS.dg,readDigestAt,Vector.getElem_ofFn,getD_drop']
    rw [getD_take' _ (by omega)]
    simp [Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD]
  refine List.ext_getElem (by rw [List.length_map,List.length_range,packBytes_digest_length]) ?_
  intro i hi hj
  have d := tape_digest (c := c) (π := π) (L := L) align size le_rfl (i := i) (by simp at hi; exact hi)
  rw [digest,List.getD_eq_getElem _ _ hj] at d
  rw [List.getElem_map,List.getElem_range]
  exact d

end Packed674.Unified.Machine
