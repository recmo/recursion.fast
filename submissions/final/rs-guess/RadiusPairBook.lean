import RadiusPairCatalog

namespace RadiusHistory.AuxDebit.PairCheck
open Finset
noncomputable section

structure Raw where
  t : ℕ
  w : ℕ
  A : ℕ
  β : ℕ
  C : ℕ
  fee : ℤ

def Raw.term (r : Raw) : Term :=
  ⟨⟨r.t,r.w*r.A/r.t,r.w*r.β/r.t,r.w*r.C/r.t⟩,(r.w:ℤ)*r.fee⟩

structure Book where
  k : ℕ
  m : ℕ
  n : ℕ
  L : ℕ
  δ : ℕ
  c : ℕ
  b : ℕ
  v : Weights
  trials : List Raw

namespace Book
variable (B : Book)

def row (tab : ℕ) := catalogRow (B.trials.map Raw.term) B.v B.k B.m B.n
  B.c B.b B.δ (entry tab 0)

def valid : Bool :=
  decide (0 < B.m ∧ 0 < B.n ∧ 0 < B.L ∧ M^2 ≤ B.L * B.δ^2 ∧
    2 ≤ B.c ∧ 2 ≤ B.b ∧ (B.c < B.b ∨ B.trials.length = 0)) &&
  B.trials.all fun r => decide (2 ≤ r.t ∧ (r.t = B.c ∨ B.b ≤ r.t))

variable {α ι : Type} [Fintype α] [Fintype ι] (P : Maximum α ι)

theorem result {tab : ℕ} (htab : validTable tab B.L 1025 = true)
    (ok : B.valid = true) (check : (B.row tab).Passes tab)
    (eta : P.polynomial.law.eta ≤ 1/(B.L:ℝ))
    (size : B.m/(B.n:ℝ) * Fintype.card ι ≤ P.m)
    (frequency : avg P.p P.polynomial.law.y ≤ B.k/(B.m:ℝ))
    (hc : avg P.p (P.polynomial.law.tail B.c 2) ≤ B.k/(B.m:ℝ))
    (hb : B.k/(B.m:ℝ) ≤ avg P.p (P.polynomial.law.tail B.b 2) ∨
      (B.trials = [] ∧ B.v.l = 0)) :
    ∃ r ∈ B.trials, 0 < earned P (B.k/(B.m:ℝ)) r.term.trial := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨hm,hn,hL,budget,pc,pb,bracket⟩,items⟩ := ok
  let T : Floor.Table (P.polynomial.law.eta/4) :=
    ⟨tab,B.L,hL,div_le_div_of_nonneg_right eta (by norm_num),htab⟩
  let us := B.trials.map Raw.term
  have dataOK (u : Term) (hu : u ∈ us) :
      2 ≤ u.offer.t ∧ (u.offer.t = B.c ∨ B.b ≤ u.offer.t) := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
    exact items r hr
  have matched := catalog_matches us B.v B.k B.m B.n B.c B.b B.δ (entry tab 0)
    hm hn pc pb (fun u hu => (dataOK u hu).1)
  have empty (he : B.trials = []) : (univ : Finset (Fin us.length)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i _
    have hi := i.isLt
    simp [us,he] at hi
  have cost : P.polynomial.law.eta ≤ (B.δ/(M:ℝ))^2 := by
    apply eta.trans
    rw [div_pow,div_le_div_iff₀ (by positivity) (pow_pos pos _),one_mul,mul_comm]
    exact_mod_cast budget
  obtain ⟨i,_,win⟩ := row_result P (B.row tab) T univ
    (fun i => (us.get i).offer) (fun i => (us.get i).trial) B.v.dual
    (B.m/(B.n:ℝ)) (B.k/(B.m:ℝ)) (B.δ/(M:ℝ)) check matched
    (fun i _ => (dataOK _ (List.get_mem _ i)).2) (bracket.imp_right (fun h => empty (List.eq_nil_of_length_eq_zero h)))
    (by positivity) size frequency hc (hb.imp_right fun h =>
      ⟨empty h.1,by simp [Weights.dual,h.2]⟩) (div_nonneg (Nat.cast_nonneg _) pos.le) cost
  obtain ⟨r,hr,er⟩ := List.mem_map.mp (show us.get i ∈ B.trials.map Raw.term from List.get_mem _ _)
  exact ⟨r,hr,by rw [er]; exact win⟩

end Book
end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.Book.result
