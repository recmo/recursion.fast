import RadiusGroupTerms

namespace RadiusCollect
open RadiusHistory RadiusChord RadiusShorten.Grouped Finset
noncomputable section

def basePrice (g : Bid) (f : ℕ) (tail : ℤ) :=
  (f:ℤ)+g.pairLog-bias+tail+↑(g.count-1:ℕ)*g.miss

def clipPrice (rank f : ℕ) := bias-rank-f

def weighted (g : Bid) (x y : Fin g.count → ℝ) :=
  ∑ i, i.val*(x i-y i)

theorem weighted_nn (d : Data) (ok : Admissible d) (g : Bid) (start : ℕ) :
    0 ≤ weighted g (fun i => d.one (start+i.val)) (fun i => d.two (start+i.val)) :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (tails d ok _).2.1)

theorem expand (s : Shape) (g : Bid) (f rank : ℕ) (tail : ℤ)
    (x y : Fin g.count → ℝ) (a b : ℝ) :
    RadiusShorten.U * (s.m * (linearSite g f tail x y +
        (-RadiusShorten.biasedLog rank-RadiusShorten.scaledLog f)*a +
        money (g.second s.k f)*b)) =
    s.m * (-(g.miss:ℝ)*weighted g x y +
      (basePrice g f tail*(∑ i, x i) + clipPrice rank f*a) +
      (↑((g.beta:ℤ)-basePrice g f tail)* (∑ i, y i) + g.second s.k f*b)) := by
  simp only [linearSite,weighted,Bid.delta,Bid.firstPrice,basePrice,clipPrice,
    RadiusShorten.biasedLog,RadiusShorten.scaledLog,money,Int.cast_sub,Int.cast_natCast]
  norm_num [RadiusShorten.U,bias]
  ring

structure Coeffs where
  diff : ℤ
  one : Terms
  two : Terms

def collect (s : Shape) (rows : List Row) (g : Bid)
    (w den tail : ℤ) (f rank w1 w2 : ℕ) : Coeffs :=
  let b := basePrice g f tail
  ⟨(-w*s.m*g.miss)/den,
    terms s rows w1 g.count w (clipPrice rank f) b den,
    terms s rows w2 g.count w (g.second s.k f) ((g.beta:ℤ)-b) den⟩

def Coeffs.eval (v : Coeffs) (d : Data) (g : Bid) (start w1 w2 : ℕ) :=
  let x := fun i : Fin g.count => d.one (start+i.val)
  let y := fun i : Fin g.count => d.two (start+i.val)
  v.diff*weighted g x y + evaluate d x w1 v.one + evaluate d y w2 v.two

theorem collect_le (s : Shape) (rows : List Row) (g : Bid)
    (w den tail : ℤ) (f rank start w1 w2 : ℕ)
    (d : Data) (ok : Admissible d) (hm : 0 < s.m) (hd : 0 < den) :
    (collect s rows g w den tail f rank w1 w2).eval d g start w1 w2 * den ≤
      w * (RadiusShorten.U * d.group s rows f rank start g tail w1 w2) := by
  let x := fun i : Fin g.count => d.one (start+i.val)
  let y := fun i : Fin g.count => d.two (start+i.val)
  have first (i) : 0 ≤ x i ∧ x i ≤ 1 := by
    obtain ⟨a,b,c⟩ := tails d ok (start+i.val)
    exact ⟨a.trans b,c⟩
  have second (i) : 0 ≤ y i ∧ y i ≤ 1 := by
    obtain ⟨a,b,c⟩ := tails d ok (start+i.val)
    exact ⟨a,b.trans c⟩
  let b := basePrice g f tail
  have pay := add_le_add (add_le_add
    (floor_mul (-w*s.m*g.miss) den hd (weighted_nn d ok g start))
    (terms_le d s rows x w1 w (clipPrice rank f) b den hm hd ok first))
    (terms_le d s rows y w2 w (g.second s.k f) ((g.beta:ℤ)-b) den hm hd ok second)
  rw [Coeffs.eval]
  dsimp only [collect,Data.group]
  rw [add_mul,add_mul,expand]
  simp only [Fintype.card_fin] at pay
  apply pay.trans
  unfold x y b
  push_cast
  exact le_of_eq (by ring)

end
end RadiusCollect
#print axioms RadiusCollect.collect_le
