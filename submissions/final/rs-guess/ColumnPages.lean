import ColumnPacking

namespace Packed674.Columns14
open LeanVM.Parameters Lvm6
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- 169 ranked pages, each with 8192 low-subfield limbs. -/
abbrev Pages := Fin 169 → Fin 8192 → ↥Lvm6.Subfield32.low

theorem rank_inverse : ∀ i : Fin 169,
    SparsePages.unrank i.val < 256 ∧ SparsePages.rank (SparsePages.unrank i.val) = i.val := by
  decide +kernel

theorem unrank_inverse : ∀ i : Fin 256,
    SparsePages.unrank (SparsePages.rank i.val) = i.val := by
  decide +kernel

def pageStack (q : Pages) : Stack := fun i =>
  if h : i < 2^21 ∧ live i then
    (q ⟨SparsePages.rank (i/8192),h.2⟩ ⟨i%8192, by omega⟩).val
  else 0

def readPage (q : Stack) (d : Fin 169) (j : Fin 8192) : K :=
  q (SparsePages.unrank d.val * 8192 + j.val)

theorem page_support (q : Pages) : Supported (pageStack q) := by
  intro i _ h
  simp [pageStack,h]

theorem page_low (q : Pages) (i : Nat) (_ : i < 2^21) :
    pageStack q i ∈ Lvm6.Subfield32.low := by
  unfold pageStack
  split
  · exact Subtype.property _
  · exact zero_mem _

theorem read_stack (q : Pages) (d : Fin 169) (j : Fin 8192) :
    readPage (pageStack q) d j = (q d j).val := by
  obtain ⟨hu,hr⟩ := rank_inverse d
  have h : SparsePages.unrank d.val * 8192 + j.val < 2^21 := by omega
  have hd : (SparsePages.unrank d.val * 8192 + j.val)/8192 = SparsePages.unrank d.val := by omega
  have hm : (SparsePages.unrank d.val * 8192 + j.val)%8192 = j.val := by omega
  unfold readPage pageStack
  rw [dite_eq_left (And.intro h (show live _ by unfold live; rw [hd,hr]; exact d.isLt))]
  congr 2
  · exact Fin.ext ((congrArg SparsePages.rank hd).trans hr)
  · exact Fin.ext hm

/-- Exact recovery, with the subfield and support conditions built into the source type. -/
theorem pages_roundtrip (q : Pages) (d : Fin 169) (j : Fin 8192) :
    readPage (recover (extend (compact (pageStack q)))) d j = (q d j).val := by
  have h := (rank_inverse d).1
  rw [← read_stack q d j]
  unfold readPage
  exact compact_roundtrip _ (page_support q) (page_low q) _ (by omega)

theorem pages_injective : Function.Injective (fun q : Pages => compact (pageStack q)) := by
  intro q q' h
  change compact (pageStack q) = compact (pageStack q') at h
  funext d j
  apply Subtype.ext
  rw [← pages_roundtrip q d j, ← pages_roundtrip q' d j,h]

theorem capacity :
    169 * 8192 = 4 * (8 * 24832 + 6 * 24576) ∧
    14 * 24832 = 169 * 2048 + 1536 := by decide

end
end Packed674.Columns14

#print axioms Packed674.Columns14.pages_roundtrip
#print axioms Packed674.Columns14.pages_injective
