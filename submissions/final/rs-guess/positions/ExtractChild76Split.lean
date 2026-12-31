import ExtractChild76
import SparsePack012

namespace Packed674.ExtractChild76
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
  Lvm6.Inner4Ary.XDesc
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

def Stores (s : St) (q : Stack) : Prop :=
  ∀ m < 128, ∀ r < 32768, rd s.M (columns + 2^22 * (2*m) + r) = (q (m*32768+r)).toBitVec

theorem split_sem (I : Array Word) (s : St) (ok : Inv s.M) (sz : 2^36 ≤ s.M.size)
    (n : Nat) (hn : n ≤ 256) :
    let t := semXIR I (splitCols n) s
    Inv t.M ∧ t.o = s.o ∧ t.M.size = s.M.size ∧
    (∀ m < n, ∀ r < stride4, rd t.M (Unified.Machine.source m + r) = rd s.M (source m + r)) ∧
    ∀ x, regs ≤ x → x < Unified.Machine.columns → rd t.M x = rd s.M x := by
  induction n with
  | zero =>
    simp only [splitCols,semXIR,runPrims,List.foldl]
    exact ⟨ok,trivial,trivial,fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ _ => trivial⟩
  | succ k ih =>
    let t := semXIR I (splitCols k) s
    obtain ⟨inv,out,size,read,frame⟩ := ih (by omega)
    have mem : 2^36 ≤ t.M.size := by rw [show t.M.size = s.M.size from size]; exact sz
    have low : regs ≤ source k := by unfold regs source columns; omega
    have high : source k + stride4 ≤ Unified.Machine.columns := by
      unfold source columns stride4 Unified.Machine.columns; omega
    have dst : Unified.Machine.columns ≤ Unified.Machine.source k := by unfold Unified.Machine.source; omega
    have endAt : Unified.Machine.source k + stride4 ≤ 2^36 := by
      unfold Unified.Machine.source Unified.Machine.columns stride4; omega
    obtain ⟨copies,other,valid⟩ := mcpIR_sem I t inv (n := stride4) (src := source k)
      (dst := Unified.Machine.source k) (str := 1) (by decide)
      (by rw [one_mul]; omega) (by decide) ((by decide : regs ≤ Unified.Machine.columns).trans dst)
      (by omega) (endAt.trans mem) (fun i hi => Or.inl (by rw [one_mul]; omega))
      (fun i _ => by omega)
    dsimp only
    rw [splitCols,semXIR_seq]
    refine ⟨valid,(sem_o I _ t (hasOut_mcpIR _ _ _ _)).trans out,
      (size_sem ..).trans size,?_,?_⟩
    · intro m hm r hr
      by_cases eq : m = k
      · subst m
        rw [copies r hr,one_mul]
        exact frame _ (by omega) (by omega)
      · have early : Unified.Machine.source m + r < Unified.Machine.source k := by
          unfold Unified.Machine.source; unfold stride4 at hr; omega
        exact (other _ (by unfold regs Unified.Machine.source Unified.Machine.columns; omega)
          (Or.inl early)).trans (read m (by omega) r hr)
    · intro x l h
      exact (other x l (Or.inl (lt_of_lt_of_le h dst))).trans (frame x l h)

theorem split_stores (I : Array Word) (s : St) (q : Stack) (ok : Inv s.M) (sz : 2^36 ≤ s.M.size)
    (stored : Stores s q) :
    let t := semXIR I (splitCols 256) s
    Inv t.M ∧ t.o = s.o ∧ t.M.size = s.M.size ∧ Unified.Machine.Stores t q := by
  obtain ⟨inv,o,z,copies,_⟩ := split_sem I s ok sz 256 le_rfl
  refine ⟨inv,o,z,?_⟩
  intro m hm r hr
  rw [copies m hm r hr,source,Nat.add_assoc]
  unfold stride4 at hr ⊢
  rw [stored (m/2) (by omega) _ (by omega)]
  rw [show m / 2 * 32768 + (16384 * (m % 2) + r) = m * 16384 + r by omega]

end Packed674.ExtractChild76
