import RadiusGroupLocal
import RadiusBinomial

namespace RadiusCollect
open RadiusBinaryBlocks Finset
noncomputable section

theorem first_sum (x : ℝ) (j r : ℕ) :
    (∑ i : Fin r, firstHit (j+1+i.val) x) = r - (interval x j r).miss := by
  have eq (i : ℕ) : j+1+i = j+i+1 := by omega
  simp only [firstHit,eq,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,interval,sumPair,term,← Fin.sum_univ_eq_sum_range]

theorem next_sum (x : ℝ) (j r : ℕ) :
    (∑ i : Fin r, nextHit (j+1+i.val) x) = r - (interval x j r).mass := by
  have eq (i : ℕ) : j+1+i = j+i+1 := by omega
  simp only [nextHit,sum_sub_distrib,first_sum]
  simp only [eq,interval,sumPair,Pair.mass,term,← Fin.sum_univ_eq_sum_range,sub_add_eq_sub_sub]

theorem index_eq (x : ℝ) (j r : ℕ) :
    index (j+1) r x = ((term x j).mul (analytic x r).weighted).one := by
  have eq (i : ℕ) :
      i*(firstHit (j+1+i) x-nextHit (j+1+i) x) =
        (term x j).miss*(i*(term x (i+1)).one)+(term x j).one*(i*(term x (i+1)).miss) := by
    have e : firstHit (j+1+i) x-nextHit (j+1+i) x = (term x (j+1+i)).one := by
      simp only [nextHit,sub_sub_cancel,term]
    rw [e,show j+1+i = j+(i+1) by omega,term_add]
    simp only [Pair.mul]
    ring
  simp only [index,eq,← Fin.sum_univ_eq_sum_range,analytic,sumPair,Pair.scale,Pair.mul,
    sum_add_distrib,← mul_sum]

theorem index_lower {p q : Pair} {a b : ℝ} (x : ℝ) (j r : ℕ)
    (u : Below p (term x j) a) (v : Below q (analytic x r).weighted b) :
    (p.mul q).one ≤ index (j+1) r x := by
  rw [index_eq]
  exact add_le_add (mul_le_mul u.miss v.one v.pos (u.zero.trans u.miss))
    (mul_le_mul u.one v.miss v.zero (u.pos.trans u.one))

end
end RadiusCollect
#print axioms RadiusCollect.index_lower
