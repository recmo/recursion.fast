import RadiusPairBundle

namespace RadiusHistory.AuxDebit.PairCheck
open RadiusShorten Finset
open scoped Classical
noncomputable section

variable {ι F : Type} [Fintype ι] [Field F] [Fintype F] {x : ι → F}

theorem separate (p q : List Protocol)
    (safe : x ∉ Protocol.exceptions ι F (p ++ q)) :
    x ∉ Protocol.exceptions ι F p ∧ x ∉ Protocol.exceptions ι F q := by
  induction p with
  | nil => exact ⟨notMem_empty _,safe⟩
  | cons a p ih =>
    rw [List.cons_append,Protocol.exceptions,mem_union,not_or] at safe
    obtain ⟨hp,hq⟩ := ih safe.2
    exact ⟨by rw [Protocol.exceptions,mem_union,not_or]; exact ⟨safe.1,hp⟩,hq⟩

theorem Bundle.finish (G : Bundle) {tab L bits : ℕ} {bs : List Book}
    (test : Threshold G.B.p.k G.B.m G.B.n L bits)
    (route : Route tab G.B.p.k G.B.m G.B.n L 2 bs)
    (htab : validTable tab L 1025 = true) (cover : coversTrials G.ws bs = true)
    (field : Fintype.card F = 2^64) (sites : Fintype.card ι = G.B.n)
    (small : G.B.n ≤ 12582912)
    (safe : x ∉ Protocol.exceptions ι F G.protocols)
    (aux : ∀ row ∈ G.B.p.rows, AuxBound x univ row.j row.gap row.bits) :
    AuxBound x univ G.B.p.k G.B.gap bits :=
  scalar_limit test route htab sites rfl x (G.upper cover field sites small safe aux)

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.Bundle.finish
