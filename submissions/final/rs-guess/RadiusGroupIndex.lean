import RadiusGroupBucket

namespace RadiusCollect
open RadiusHistory RadiusChord RadiusShorten.Grouped Finset
noncomputable section

def index (f r : ℕ) (x : ℝ) :=
  ∑ i : Fin r, i.val * (firstHit (f+i.val) x - nextHit (f+i.val) x)

theorem weight_sum (r : ℕ) :
    ∑ i : Fin r, (i.val:ℝ) = r*((r:ℝ)-1)/2 := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
    ring

variable {l h t : ℝ}

theorem index_bound (w : Window l h t) (f r : ℕ) :
    let e := 3 * err3 l h f (f+r-1) * (r*((r:ℝ)-1)/2)
    mix t (index f r l-e) (index f r h-e) ≤ index f r (mix t l h) := by
  let c := 3 * err3 l h f (f+r-1)
  have step (i : Fin r) :
      mix t (i.val * (firstHit (f+i.val) l-nextHit (f+i.val) l))
        (i.val * (firstHit (f+i.val) h-nextHit (f+i.val) h)) - c*i.val ≤
      i.val * (firstHit (f+i.val) (mix t l h)-nextHit (f+i.val) (mix t l h)) := by
    have e := (errors w (Nat.le_add_right f i.val) (by omega : f+i.val ≤ f+r-1)).2.2.1
    have a := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg i.val)
    unfold c residual mix at *
    linarith only [a]
  have sum := sum_le_sum (s:=univ) (fun i _ => step i)
  simp only [mix,sum_sub_distrib,sum_add_distrib,← mul_sum,weight_sum] at sum
  dsimp only [mix,index]
  unfold c at sum
  linarith only [sum]

end
end RadiusCollect
#print axioms RadiusCollect.index_bound
