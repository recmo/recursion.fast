import RadiusPairCertified

namespace RadiusHistory.AuxDebit.PairCheck
open RadiusShorten Finset
noncomputable section

def Raw.key (r : Raw) := (r.t,r.A,r.β,r.C,r.fee)

theorem Raw.identical {r s : Raw} (eq : r.key = s.key)
    {α ι : Type} [Fintype α] [Fintype ι] (P : Maximum α ι) (a : ℝ) :
    r.score P a = s.score P a := by
  simp only [key,Prod.mk.injEq] at eq
  simp only [score,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2]

def coversTrials (ws : List Ticket) (bs : List Book) :=
  bs.all fun b => b.trials.all fun r => ws.any fun w => decide (r.key = w.r.key)

structure Bundle where
  B : Batch
  sound : Sound B.p
  valid : B.Checks
  ws : List Ticket
  checked : (ws.all fun w => decide (w.Checks B)) = true

namespace Bundle
variable (G : Bundle)

def one (w : {w // w ∈ G.ws}) :=
  Design.protocol (w.val.certified G.B G.sound G.valid
    (of_decide_eq_true (List.all_eq_true.mp G.checked _ w.property)))

def protocols := G.ws.attach.map G.one

theorem length : G.protocols.length = G.ws.length := by simp [protocols]

variable {ι F : Type} [Fintype ι] [Field F] [Fintype F] {x : ι → F}

theorem upper {bs : List Book} (matchRows : coversTrials G.ws bs = true)
    (field : Fintype.card F = 2^64) (sites : Fintype.card ι = G.B.n)
    (small : G.B.n ≤ 12582912) (safe : x ∉ Protocol.exceptions ι F G.protocols)
    (aux : ∀ row ∈ G.B.p.rows, AuxBound x univ row.j row.gap row.bits) :
    TrialBound x G.B.p.k G.B.m bs := by
  intro α _ P f ok size atoms b hb r hr
  simp only [coversTrials,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at matchRows
  obtain ⟨w,hw,eq⟩ := matchRows b hb r hr
  let i : {w // w ∈ G.ws} := ⟨w,hw⟩
  have mem : G.one i ∈ G.protocols :=
    List.mem_map.mpr ⟨i,List.mem_attach _ _,rfl⟩
  have price : Priced w.r (G.one i) (Fintype.card ι) G.B.p.k P.m := by
    rw [sites,size]
    exact w.priced G.B G.sound G.valid
      (of_decide_eq_true (List.all_eq_true.mp G.checked _ hw))
  rw [Raw.identical eq,← size]
  exact nonpositive P w.r (G.one i) f price field (Protocol.avoids _ safe mem)
    (sites.le.trans small) aux ok atoms

end Bundle
end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.Bundle.upper
