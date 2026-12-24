import PackedGather
import PackedList

namespace Packed674.Layer
open RecursionFast Lvm Lvm.X Lvm.Bip Lvm6 Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Packed674.Recovery PackedTable
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

def lanesWord {n : Nat} (rows : Fin n → ByteArray) : Wd E2 n 4 :=
  fun b => values rows (laneIndex b)

def lanesPoly (T : Tup E2 4) (i : Fin 16) := T (laneIndex.symm i)

theorem lanes_agree {n : Nat} (dom : Fin n ↪ E2) (rows : Fin n → ByteArray) (T : Tup E2 4) :
    agree dom (lanesPoly T) (values rows) = agree dom T (lanesWord rows) := by
  ext i
  rw [mem_agree,mem_agree]
  constructor
  · intro h b
    simpa only [lanesPoly,lanesWord,Equiv.symm_apply_apply] using h (laneIndex b)
  · intro h b
    simpa only [lanesPoly,lanesWord,Equiv.apply_symm_apply] using h (laneIndex.symm b)

theorem batch_lift {c : Digest} {π : Proof} {L : Log} {l : Layer} {k : Fin 3}
    {r : Reader c π L} {root : Digest} {M : Mem}
    {pos : Fin (Rows.quota k) → Nat} {rows : Fin (Rows.quota k) → ByteArray}
    (h : l.BatchInput k r root pos rows M)
    (s : St) (hs : Inv s.M) (hm : s.M = M)
    (dom : Fin (Rows.quota k) ↪ K) (hx : ∀ i, dom i = rdK M (Rows.coords + i.val))
    (B : Tup E2 4 → Prop) (Q : Wd E2 (Rows.quota k) 0) (bad : Tup E2 0 → Prop)
    (lift : Locate.Lift (extension dom) (lanesWord rows) (Recovery.degree k) B Q bad 4)
    (U : Tup E2 0) (hd : DegLE (Recovery.degree k) U) (good : ¬ bad U)
    (matchAll : ∀ i, i ∈ agree (extension dom) U Q) :
    let t := semXIR (crTape c π L) (.seq (l.batch k r.base r.slot) (Decoder.columns k)) s
    Inv t.M ∧ ∃ T : Tup E2 4, DegLE (Recovery.degree k) T ∧ ¬ B T ∧
      ∀ n < 32, ∀ j ≤ Recovery.degree k, rdK t.M (Decoder.destination k n+j) =
        Samples.project k n ((lanesPoly T (Recovery.slot n)).coeff j) := by
  have sub : univ ⊆ agree (extension dom) U Q := fun i _ => matchAll i
  obtain ⟨T,ht,miss,hb⟩ := lift U univ 0 hd
    (by rw [sdiff_eq_empty_iff_subset.mpr sub]; simp) good
  rw [zero_add,← lanes_agree] at miss
  obtain ⟨hv,_,hy⟩ := batch_decode h s hs hm dom hx (lanesPoly T)
    (fun b => ht (laneIndex.symm b)) miss
  exact ⟨hv,T,ht,hb,hy⟩

end
end Packed674.Layer
