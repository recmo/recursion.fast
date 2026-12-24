section ScopeSparseTransport
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

/-- Conditions needed for the unmodified direct tape readers. -/
structure SparseInput (π : Proof) : Prop where
  fits : 21224 ≤ π.size
  front : Front.expand π = Front.expand (Chain.sparseRestore π)
  roots : ∀ k : Fin 3, π.extract (rootOffset k) (rootOffset k+32) =
    (Chain.sparseRestore π).extract (rootOffset k) (rootOffset k+32)
  tails : ∀ k : Fin 3, π.extract (highOffset k) (highOffset k+16*highCount k) =
    (Chain.sparseRestore π).extract (highOffset k) (highOffset k+16*highCount k)

def sparseCheck (π logical : Proof) : Bool :=
  decide (21224 ≤ π.size) && (Front.expand π == Front.expand logical) &&
  (List.finRange 3).all fun k =>
    (π.extract (rootOffset k) (rootOffset k+32) ==
      logical.extract (rootOffset k) (rootOffset k+32)) &&
    (π.extract (highOffset k) (highOffset k+16*highCount k) ==
      logical.extract (highOffset k) (highOffset k+16*highCount k))

theorem sparse_checked (π : Proof) (h : sparseCheck π (Chain.sparseRestore π) = true) : SparseInput π := by
  simp only [sparseCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  exact ⟨h.1.1,h.1.2,fun k => (h.2 k (List.mem_finRange k)).1,
    fun k => (h.2 k (List.mem_finRange k)).2⟩

theorem SparseInput.root {π : Proof} (s : SparseInput π) {k : Fin 3} {r : Digest}
    (h : RootBytes k (Chain.sparseRestore π) r) : RootBytes k π r := by
  obtain ⟨u,ep,ek,_,er⟩ := h.bytes
  refine ⟨{u with pi := π},rfl,ek,?_,?_⟩
  · change u.k+32 ≤ π.size
    rw [ek]
    exact (by fin_cases k <;> decide : rootOffset k+32 ≤ 21224).trans s.fits
  · rw [←er]
    simp only [Wire.seedRoot,ek,ep,s.roots]

theorem SparseInput.high {π : Proof} (s : SparseInput π) {k : Fin 3} {p : Array FE2}
    (h : HighBytes k (Chain.sparseRestore π) p) : HighBytes k π p := by
  have len : highOffset k + 16 * highCount k ≤ π.size :=
    (by fin_cases k <;> decide : highOffset k + 16 * highCount k ≤ 21224).trans s.fits
  refine ⟨len,?_⟩
  intro i hi
  rw [←readE_slice π _ _ (16*i) len (by omega),s.tails,
    readE_slice _ _ _ (16*i) h.len (by omega)]
  exact h.data i hi

end Packed674.Machine
end ScopeSparseTransport
