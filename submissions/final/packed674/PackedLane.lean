import PackedDivision

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Polynomial
open Samples (degree sample width)
open Rows (quota)
open RowFold (rounds)
open Finset

def lane (l : Fin 3) (k : Nat) : XIR := .seq (solveRows l k) (quotient l)

-- The coordinate buffer contains distinct points. This theorem handles
-- arbitrary errors at up to four of the selected points in one limb.
theorem lane_sem (l : Fin 3) (k : Nat) (hk : k < width l)
    (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {m : Nat} (dom : Fin m ↪ K) (hm : m = quota l)
    (hx : ∀ i : Fin m, dom i = rdK s.M (Rows.coords + i.val))
    (Q : K[X]) (hd : Q.natDegree ≤ degree l)
    (miss : (univ.filter fun i => Q.eval (dom i) ≠ sample l s.M k i.val).card ≤ 4) :
    let t := semXIR I (lane l k) s
    Inv t.M ∧ Result l t.M Q ∧
    ∀ z, 196 < z → Outside (span l) z → rd t.M z = rd s.M z := by
  let a := semXIR I (solveRows l k) s
  let q := fun i : Fin m => sample l s.M k i.val
  let xs := List.finRange m
  let r := Solver.run dom q (degree l) xs
  obtain ⟨ha,hb,hw,hf⟩ := solve_sem I s hs hz dom hm hx k hk
  have hc : xs.length = degree l + 2 * rounds l + 1 := by
    rw [show xs = List.finRange m from rfl,List.length_finRange,hm,Samples.count_eq]
  have fit := Solver.solves dom q xs (List.nodup_finRange _) hc
  have many : degree l + 2 * rounds l < xs.toFinset.card := by
    rw [List.toFinset_card_of_nodup (List.nodup_finRange _),hc]
    omega
  have prod := exact_product fit hd many (le_trans (card_le_card
    (Finset.filter_subset_filter _ (Finset.subset_univ _))) miss)
  have bounds := after_bounds l dom q m hm.le
  dsimp only [afterRows] at bounds
  rw [List.take_of_length_le (by rw [List.length_finRange])] at bounds
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨hi,he,hg⟩ := quotient_sem l I a ha size r hb hw bounds.1 bounds.2.1
    Q fit.nz fit.deg hd prod
  rw [lane,semXIR_seq]
  exact ⟨hi,he,fun z hl ho => (hg z (by omega) ho).trans (hf z hl ho)⟩

theorem lane_static (l : Fin 3) (k : Nat) :
    WF (lane l k) ∧ NoLoopT (lane l k) ∧ hasOut (lane l k) = false ∧
    sizeIR (lane l k) ≤ 788 + quotientSize l + 1 ∧
    ∀ t, cost (lane l k) t ≤ levelSteps l + quotientSteps l + 1 := by
  obtain ⟨hw,hl,ho,hz,hc,_⟩ := solve_static l k
  obtain ⟨aw,al,ao,az,ac,_⟩ := quotient_static l
  exact ⟨⟨hw,aw⟩,⟨hl,al⟩,by simp [lane,hasOut,ho,ao],
    by rw [lane,sizeIR]; exact Nat.succ_le_succ (Nat.add_le_add hz az),
    fun t => by rw [lane,cost]; exact Nat.succ_le_succ (Nat.add_le_add (hc t) (ac t))⟩
end Lvm6.Balanced.Decoder
