import RadiusDebit

namespace RadiusShorten.Grouped
noncomputable section

def size : List Bid → ℕ
  | [] => 0
  | g::gs => g.count + size gs

theorem final_index (gs : List Bid) (i m : ℕ) :
    (gs.foldl (add Bid.count Bid.weight) (i,m)).1 = i + size gs := by
  induction gs generalizing i m with
  | nil => simp [size]
  | cons g gs ih => simp only [List.foldl_cons,add,ih,size,add_assoc]

def select (gs : List Bid) (i : ℕ) :=
  lookup Bid.count ⟨0,0,0,0,0,0,0,0⟩ gs i

def totalMiss : List Bid → ℤ
  | [] => 0
  | g::gs => totalMiss gs + (g.count:ℤ)*g.miss

def after : List Bid → ℕ → ℤ
  | [], _ => 0
  | g::gs, j => if j ≤ g.count then totalMiss gs + ((g.count-j:ℕ):ℤ)*g.miss
    else after gs (j-g.count)

theorem after_zero (gs : List Bid) : after gs 0 = totalMiss gs := by
  cases gs <;> simp [after,totalMiss]

theorem after_rest (gs : List Bid) (g : Bid) {i : ℕ} (le : g.count ≤ i) :
    after (g::gs) i = after gs (i-g.count) := by
  rcases le.eq_or_lt with rfl|lt
  · simp [after,after_zero]
  · rw [after,ite_eq_right (not_le.mpr lt)]

theorem after_last (gs : List Bid) : after gs (size gs) = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [size,after_rest gs g (by omega),Nat.add_sub_cancel_left,ih]

theorem select_mem (gs : List Bid) (i : ℕ) (lt : i < size gs) : select gs i ∈ gs := by
  induction gs generalizing i with
  | nil => simp [size] at lt
  | cons g gs ih =>
    rw [size] at lt
    unfold select
    rw [lookup]
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ (by omega))

theorem after_step (gs : List Bid) (i : ℕ) (lt : i < size gs) :
    after gs i = after gs (i+1) + (select gs i).miss := by
  induction gs generalizing i with
  | nil => simp [size] at lt
  | cons g gs ih =>
    rw [size] at lt
    unfold select
    rw [lookup]
    split
    · rename_i h
      rw [after,ite_eq_left h.le,after,ite_eq_left (by omega : i+1 ≤ g.count),
        show g.count-i = g.count-(i+1)+1 by omega,Nat.cast_add,Nat.cast_one]
      ring
    · rename_i h
      rw [after_rest gs g (by omega),after_rest gs g (by omega),
        show i+1-g.count = i-g.count+1 by omega]
      exact ih _ (by omega)

theorem prices_sum (c : Limits) (k f : ℕ) (gs : List Bid) :
    (prices c k f gs).1 = totalMiss gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [prices,totalMiss,ih]

def Within (c : Limits) (k f : ℕ) (g : Bid) (s : ℤ) :=
  let pair := (f:ℤ) + (g.pairLog:ℤ) - bias + s
  pair ≤ c.high ∧ (g.beta:ℤ)-pair ≤ c.span-c.high ∧
  0 ≤ g.second k f ∧ g.second k f ≤ c.clip

theorem endpoints {c : Limits} {k f : ℕ} (gs : List Bid) (ok : (prices c k f gs).2 = true)
    (i : ℕ) (lt : i < size gs) : Within c k f (select gs i) (after gs (i+1)) := by
  induction gs generalizing i with
  | nil => simp [size] at lt
  | cons g gs ih =>
    simp only [prices,Bool.and_eq_true,decide_eq_true_eq,prices_sum] at ok
    obtain ⟨⟨⟨⟨⟨prev,neg⟩,high⟩,diff⟩,lo⟩,hi⟩ := ok
    rw [size] at lt
    unfold select
    rw [lookup]
    split
    · rename_i h
      rw [after,ite_eq_left (by omega : i+1 ≤ g.count)]
      have nonpos := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (g.count-(i+1))) neg
      have low := mul_le_mul_of_nonpos_right
        (show ((g.count-(i+1):ℕ):ℤ) ≤ ↑(g.count-1:ℕ) by omega) neg
      exact ⟨by linarith only [nonpos,high],by linarith only [low,diff],lo,hi⟩
    · rw [after_rest gs g (by omega),show i+1-g.count = i-g.count+1 by omega]
      exact ih prev _ (by omega)

end
end RadiusShorten.Grouped
#print axioms RadiusShorten.Grouped.endpoints
