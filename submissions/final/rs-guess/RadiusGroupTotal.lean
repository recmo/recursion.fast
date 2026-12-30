import RadiusGroupFee

namespace RadiusCollect
open RadiusShorten RadiusShorten.Grouped RadiusChord

structure Block where
  start : ℕ
  bid : Bid
  one : ℕ
  two : ℕ
  coeffs : Coeffs

variable {γ : Type} (bid : γ → Bid) (w1 w2 : γ → ℕ)
    (s : Shape) (rows : List Row) (w den : ℤ) (f rank : ℕ)

def blocks : ℕ → List γ → List Block
  | _, [] => []
  | start, g::gs =>
    let v := collect s rows (bid g) w den (totalMiss (gs.map bid)) f rank (w1 g) (w2 g)
    ⟨start,bid g,w1 g,w2 g,v⟩ :: blocks (start+(bid g).count) gs

noncomputable section

def value (d : Data) (b : Block) := b.coeffs.eval d b.bid b.start b.one b.two

theorem blocks_le (d : Data) (ok : Admissible d) (hm : 0 < s.m) (hd : 0 < den)
    (start : ℕ) (gs : List γ) :
    ((blocks bid w1 w2 s rows w den f rank start gs).map (value d)).sum * den ≤
      w * (U * d.groups bid w1 w2 s rows f rank start gs) := by
  induction gs generalizing start with
  | nil => simp [blocks,Data.groups]
  | cons g gs ih =>
    rw [blocks,List.map_cons,List.sum_cons,add_mul,Data.groups,mul_add,mul_add]
    exact add_le_add (collect_le s rows (bid g) w den _ f rank start (w1 g) (w2 g)
      d ok hm hd) (ih _)

def score (d : Data) (n t empty N : ℕ) (cap : Limits) (gs : List γ) :=
  let q : ℤ := U*↑(t-1:ℕ)*s.k
  (payment w q n s.m s.k f rank t empty N cap:ℝ) +
    ((blocks bid w1 w2 s rows w q f rank 1 gs).map (value d)).sum

theorem score_le (d : Data) (ok : Admissible d) (hm : 0 < s.m) (hk : 0 < s.k)
    (hw : 0 ≤ w) (n t empty N : ℕ) (cap : Limits) (gs : List γ)
    (ht : 1 < t) (hn : 0 < N) :
    score bid w1 w2 s rows w f rank d n t empty N cap gs ≤
      w * d.trial bid w1 w2 s rows n f rank t empty cap (1/N) gs := by
  let q : ℤ := U*↑(t-1:ℕ)*s.k
  have hp : 0 < t-1 := by omega
  have hu : 0 < U := by decide
  have hd : 0 < q := by unfold q; positivity
  have bound := add_le_add (payment_le w q n s.m s.k f rank t empty N cap hw hd hn)
    (blocks_le bid w1 w2 s rows w q f rank d ok hm hd 1 gs)
  rw [← add_mul,← mul_add,← mul_add] at bound
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < q by exact_mod_cast hd)).mp
  apply bound.trans
  unfold Data.trial q
  push_cast
  exact le_of_eq (by field_simp)

theorem sum_scores {α : Type} (xs : List α) (p q : α → ℝ) (v : ℝ)
    (ok : ∀ t ∈ xs, p t ≤ 100 * q t)
    (pos : 0 < 100*v + (xs.map p).sum) : 0 < v + (xs.map q).sum := by
  have h : (xs.map p).sum ≤ 100 * (xs.map q).sum := by
    clear pos
    induction xs with
    | nil => simp
    | cons t ts ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,mul_add]
      exact add_le_add (ok t (by simp)) (ih fun u hu => ok u (List.mem_cons_of_mem _ hu))
  have g := pos.trans_le (add_le_add (le_refl _) h)
  rw [← mul_add] at g
  exact pos_of_mul_pos_right g (by norm_num)

end
end RadiusCollect
#print axioms RadiusCollect.score_le
