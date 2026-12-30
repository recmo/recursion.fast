import RadiusGroupEncode
import RadiusGroupVector

namespace RadiusCollect.Formula
open RadiusSlotWord RadiusAlign
noncomputable section

def inside (d : ℕ) (x : ℤ) := decide (-(d:ℤ) ≤ x ∧ x ≤ d)

theorem inside_ok {d : ℕ} {x : ℤ} (h : inside d x = true) : Within d x :=
  by unfold Within; exact of_decide_eq_true h

variable (q : Formula) (d : q.Inputs → ℕ)

def limitsOK :=
  decide (q.linear.length ≤ 4096) && decide (q.squares.length ≤ 4096) &&
  inside (2^144) (q.offset d) &&
  (List.finRange q.linear.length).all (fun j => inside (2^80) (q.coeff j) && decide (d j ≤ 2^62)) &&
  (List.finRange q.squares.length).all (fun j => decide (q.weight j ≤ 2^63))

theorem limits_sound (ok : q.limitsOK d = true) : q.Limits d := by
  simp only [limitsOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_finRange,forall_const] at ok
  obtain ⟨⟨⟨⟨len,num⟩,off⟩,lin⟩,sq⟩ := ok
  exact ⟨len,num,inside_ok off,fun j => inside_ok (lin j).1,sq,fun j => (lin j).2⟩

def valuesOK (p : Point) :=
  (List.finRange q.linear.length).all (fun j => inside (d j) ((q.linear.get j).value p)) &&
  (List.finRange q.squares.length).all (fun j => inside K (q.low j p) && inside K (q.high j p))

theorem values_sound (p : Point) (ok : q.valuesOK d p = true)
    (corr : ∀ j, Within K (p.input (j+2))) : q.Values d p := by
  simp only [valuesOK,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,forall_const] at ok
  exact ⟨fun j => inside_ok (ok.1 j),fun j => inside_ok (ok.2 j).1,
    fun j => inside_ok (ok.2 j).2,corr⟩

def vectorOK (xs : Vec) :=
  (xs.drop 2).all fun x => inside K x.1 && inside K x.2

theorem vector_sound (xs : Vec) (ok : vectorOK xs = true) (j : ℕ) :
    Within K (leftInt xs (j+2)) ∧ Within K (rightInt xs (j+2)) := by
  simp only [vectorOK,List.all_eq_true,Bool.and_eq_true] at ok
  simp only [leftInt,rightInt,Nat.add_comm j 2,← List.getElem?_drop]
  cases h : (xs.drop 2)[j]? with
  | none => simp [Within]
  | some x =>
    have t := ok x (List.mem_of_getElem? h)
    exact ⟨inside_ok t.1,inside_ok t.2⟩

end
end RadiusCollect.Formula
#print axioms RadiusCollect.Formula.vector_sound
