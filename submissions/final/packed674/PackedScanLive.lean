import PackedCoverage
import PackedAccepted
import PackedChartList

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.Balanced Lvm6.Balanced.DomainLog
open Layer Adaptive.DensePruning
open scoped Classical
set_option maxRecDepth 5000

variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3}

-- Only the presence flags need initialization. Stale data limbs are harmless.
theorem scan_exact (r : Reader c π L) (hp : π.size < 2^64) (hd : (L.map Prod.fst).Nodup)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (clear : ∀ g < groups k.val, rd s.M (DomainLog.slot k.val g + 4) = 0) (j : Position k) :
    DomainLog.point (semXIR (extractorInput c π L).toArray (scan k.val) s).M k.val j.val =
      ((tree k).point j.val).runLog L := by
  have hi : (tree k).idx = k.val := by fin_cases k <;> decide
  have hj : j.val < (tree k).count := lt_of_lt_of_eq j.isLt (by fin_cases k <;> decide)
  have hg : j.val/4 < groups k.val := by
    have := j.isLt
    fin_cases k <;> simp [domainSize,groups] at * <;> omega
  rw [← Layer.extract_point c π L r.dom.hq r.dom.ht hp hd (tree k) j.val hj,hi,
    point_spec c π L r.dom.hq r.dom.ht hp hd k.isLt hg]
  unfold DomainLog.point
  rw [scan_sem c π L r.dom.hq r.dom.ht hp s hs hz k.isLt hg (by decide : 4 < 5),
    scan_sem c π L r.dom.hq r.dom.ht hp s hs hz k.isLt hg (by omega : j.val%4 < 5),
    fold_lookup _ _ _ _ hd,fold_lookup _ _ _ _ hd,clear _ hg]
  cases lookup L k.val (j.val/4) <;> simp [show j.val%4 ≠ 4 by omega]

theorem scan_live {book : Log → Ledger} {vk : Digest} (live : LiveTranscript book L vk c π)
    (r : Reader c π L) (hp : π.size < 2^64) :
    ∃ x : ∀ l, Position l → Word, (∀ l, ¬ Repeats 16 (x l)) ∧ (∀ l, ¬ MarkedFamily (x l)) ∧
      ∀ (l : Fin 3) (s : St), Inv s.M → XB.mem6B ≤ s.M.size →
      (∀ g < groups l.val, rd s.M (DomainLog.slot l.val g + 4) = 0) →
      ∀ M : Mem, (∀ j : Position l, DomainLog.point M l.val j.val =
        DomainLog.point (semXIR (extractorInput c π L).toArray (scan l.val) s).M l.val j.val) →
      ∀ j : Position l, ∀ z, DomainLog.point M l.val j.val = some z → z = (x l j).toNat := by
  obtain ⟨x,hr,hm,read,_⟩ := live.domain
  refine ⟨x,hr,hm,?_⟩
  intro l s hs hz clear M keep j z h
  rw [keep j,scan_exact r hp live.unique s hs hz clear] at h
  exact (read (tree l) l (by fin_cases l <;> decide) j z h).symm

end Packed674.Machine
