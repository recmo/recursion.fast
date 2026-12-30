import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RadiusBinaryBlocks
noncomputable section

structure Pair where
  miss : ℝ
  one : ℝ

def Pair.mass (p : Pair) := p.miss + p.one
def Pair.mul (p q : Pair) : Pair :=
  ⟨p.miss*q.miss,p.miss*q.one+p.one*q.miss⟩
def Pair.add (p q : Pair) : Pair :=
  ⟨p.miss+q.miss,p.one+q.one⟩

/-- Both coordinates round down. One allowance pays for their sum. -/
structure Below (x p : Pair) (δ : ℝ) : Prop where
  zero : 0 ≤ x.miss
  pos : 0 ≤ x.one
  miss : x.miss ≤ p.miss
  one : x.one ≤ p.one
  loss : p.mass - x.mass ≤ δ

variable {x y p q z : Pair} {a b c d : ℝ}

theorem Below.weaken (h : Below x p a) (e : a ≤ b) : Below x p b :=
  {h with loss := h.loss.trans e}

theorem Below.trans (h : Below x y a) (g : Below y p b) : Below x p (a+b) :=
  ⟨h.zero,h.pos,h.miss.trans g.miss,h.one.trans g.one,by linarith only [h.loss,g.loss]⟩

theorem Below.add (h : Below x p a) (g : Below y q b) :
    Below (x.add y) (p.add q) (a+b) := by
  refine ⟨add_nonneg h.zero g.zero,add_nonneg h.pos g.pos,add_le_add h.miss g.miss,
    add_le_add h.one g.one,?_⟩
  have l := h.loss
  have r := g.loss
  unfold Pair.mass Pair.add at *
  linarith

theorem Below.mul (h : Below x p a) (g : Below y q b)
    (hp : p.mass ≤ c) (hq : q.mass ≤ d) :
    Below (x.mul y) (p.mul q) (a*d+c*b) := by
  have pm := h.zero.trans h.miss
  have po := h.pos.trans h.one
  have qm := g.zero.trans g.miss
  have qo := g.pos.trans g.one
  refine ⟨mul_nonneg h.zero g.zero,
    add_nonneg (mul_nonneg h.zero g.pos) (mul_nonneg h.pos g.zero),
    mul_le_mul h.miss g.miss g.zero pm,
    add_le_add (mul_le_mul h.miss g.one g.pos pm) (mul_le_mul h.one g.miss g.zero po),?_⟩
  have first := mul_le_mul h.loss hq (add_nonneg qm qo)
    ((sub_nonneg.mpr (add_le_add h.miss h.one)).trans h.loss)
  have last := mul_le_mul ((add_le_add h.miss h.one).trans hp) g.loss
    (sub_nonneg.mpr (add_le_add g.miss g.one)) ((add_nonneg pm po).trans hp)
  have omitted := mul_le_mul h.one g.one g.pos po
  unfold Pair.mass Pair.mul at *
  linarith only [first,last,omitted]

def err (n δ : ℝ) := (4*n-2)*δ

theorem power_join {δ : ℝ} (h : Below x p (err a δ)) (g : Below y q (err b δ))
    (hp : p.mass ≤ 1) (hq : q.mass ≤ 1) (r : Below z (x.mul y) (2*δ)) :
    Below z (p.mul q) (err (a+b) δ) := by
  apply (r.trans (h.mul g hp hq)).weaken
  unfold err
  exact le_of_eq (by ring)

/-- Multiply the entering power by a sum of b terms. -/
theorem range_join {δ : ℝ} (h : Below x p (err a δ)) (g : Below y q (b*err b δ))
    (hp : p.mass ≤ 1) (hq : q.mass ≤ b) (r : Below z (x.mul y) (2*δ))
    (hb : 1 ≤ b) (hδ : 0 ≤ δ) : Below z (p.mul q) (b*err (a+b) δ) := by
  apply (r.trans (h.mul g hp hq)).weaken
  unfold err
  linarith only [mul_nonneg (sub_nonneg.mpr hb) hδ]

theorem sum_join {δ : ℝ} {w s : Pair} (h : Below x p (err a δ))
    (left : Below w s (a*err a δ)) (right : Below y q (b*err b δ))
    (hp : p.mass ≤ 1) (hq : q.mass ≤ b) (r : Below z (x.mul y) (2*δ))
    (ha : 0 ≤ a) (hb : 1 ≤ b) (hδ : 0 ≤ δ) :
    Below (w.add z) (s.add (p.mul q)) ((a+b)*err (a+b) δ) := by
  apply (left.add (range_join h right hp hq r hb hδ)).weaken
  unfold err
  linarith only [mul_nonneg (mul_nonneg ha (zero_le_one.trans hb)) hδ]

structure Digits where
  miss : ℕ
  one : ℕ

def Digits.value (p : Digits) (Z : ℕ) : Pair :=
  ⟨(p.miss:ℝ)/Z,(p.one:ℝ)/Z⟩

def Digits.product (x y : Digits) (Z : ℕ) : Digits :=
  ⟨x.miss*y.miss/Z,(x.miss*y.one+x.one*y.miss)/Z⟩

theorem floor_bounds (n : ℕ) {d : ℕ} (hd : 0 < d) :
    ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d ∧ (n:ℝ)/d ≤ ((n/d:ℕ):ℝ)+1 := by
  have pos : (0:ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ pos,div_le_iff₀ pos]
  have hi : n ≤ (n/d+1)*d := by
    rw [add_mul,one_mul,mul_comm (n/d),add_comm]
    have := Nat.mod_add_div n d
    have := Nat.mod_lt n hd
    omega
  exact ⟨by exact_mod_cast Nat.div_mul_le_self n d,by exact_mod_cast hi⟩

theorem rounded {Z d : ℕ} (hz : 0 < Z) (hd : 0 < d) (i j : ℕ) :
    Below (Digits.value ⟨i/d,j/d⟩ Z)
      ⟨(i:ℝ)/d/Z,(j:ℝ)/d/Z⟩ (2*(1/(Z:ℝ))) := by
  have h := floor_bounds i hd
  have g := floor_bounds j hd
  have z : (0:ℝ) < Z := by exact_mod_cast hz
  refine ⟨?_,?_,div_le_div_of_nonneg_right h.1 z.le,
    div_le_div_of_nonneg_right g.1 z.le,?_⟩
  · dsimp [Digits.value]; positivity
  · dsimp [Digits.value]; positivity
  · dsimp [Digits.value,Pair.mass]
    have h1 := div_le_div_of_nonneg_right h.2 z.le
    have h2 := div_le_div_of_nonneg_right g.2 z.le
    rw [add_div] at h1 h2
    linarith only [h1,h2]

theorem product_round {Z : ℕ} (hz : 0 < Z) (u v : Digits) :
    Below ((u.product v Z).value Z) ((u.value Z).mul (v.value Z)) (2*(1/(Z:ℝ))) := by
  convert rounded hz hz (u.miss*v.miss) (u.miss*v.one+u.one*v.miss) using 1
  · rfl
  unfold Digits.value Pair.mul
  push_cast
  congr 1 <;> ring

def initial (Z d i : ℕ) : Digits := ⟨(d-i)*Z/d,i*Z/d⟩

theorem initial_round {Z d i : ℕ} (hz : 0 < Z) (hd : 0 < d) (hi : i ≤ d) :
    Below ((initial Z d i).value Z)
      ⟨1-(i:ℝ)/d,(i:ℝ)/d⟩ (err 1 (1/(Z:ℝ))) := by
  have z : (0:ℝ) < Z := by exact_mod_cast hz
  have y : (0:ℝ) < d := by exact_mod_cast hd
  rw [show err 1 (1/(Z:ℝ)) = 2*(1/(Z:ℝ)) by unfold err; ring]
  convert rounded hz hd ((d-i)*Z) (i*Z) using 1
  · rfl
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi]
  congr 1 <;> field_simp

def Pair.scale (n : ℕ) (x : Pair) : Pair := ⟨n*x.miss,n*x.one⟩
def Digits.scale (n : ℕ) (x : Digits) : Digits := ⟨n*x.miss,n*x.one⟩
def Digits.add (x y : Digits) : Digits := ⟨x.miss+y.miss,x.one+y.one⟩

theorem value_add (x y : Digits) (Z : ℕ) :
    (x.add y).value Z = (x.value Z).add (y.value Z) := by
  simp [Digits.add,Digits.value,Pair.add,add_div]

theorem value_scale (n Z : ℕ) (x : Digits) :
    (x.scale n).value Z = (x.value Z).scale n := by
  simp [Digits.scale,Digits.value,Pair.scale,mul_div_assoc]

theorem Below.scale (h : Below x p a) (n : ℕ) :
    Below (x.scale n) (p.scale n) (n*a) := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  refine ⟨mul_nonneg hn h.zero,mul_nonneg hn h.pos,
    mul_le_mul_of_nonneg_left h.miss hn,mul_le_mul_of_nonneg_left h.one hn,?_⟩
  have ht := mul_le_mul_of_nonneg_left h.loss hn
  unfold Pair.mass Pair.scale at *
  linarith

theorem mass_mul (hp : 0 ≤ p.one) (hq : 0 ≤ q.one) :
    (p.mul q).mass ≤ p.mass*q.mass := by
  unfold Pair.mass Pair.mul
  linarith only [mul_nonneg hp hq]

structure Block (T : Type) where
  len : ℕ
  last : T
  sum : T
  weighted : T

def exactJoin (x y : Block Pair) : Block Pair :=
  ⟨x.len+y.len,x.last.mul y.last,x.sum.add (x.last.mul y.sum),
   x.weighted.add (x.last.mul (y.weighted.add (y.sum.scale x.len)))⟩

def join (Z : ℕ) (x y : Block Digits) : Block Digits :=
  ⟨x.len+y.len,x.last.product y.last Z,x.sum.add (x.last.product y.sum Z),
   x.weighted.add (x.last.product (y.weighted.add (y.sum.scale x.len)) Z)⟩

structure Valid (Z : ℕ) (x : Block Digits) (p : Block Pair) : Prop where
  positive : 1 ≤ (x.len:ℝ)
  length : p.len = x.len
  unit : p.last.mass ≤ 1
  total : p.sum.mass ≤ x.len
  last : Below (x.last.value Z) p.last (err x.len (1/(Z:ℝ)))
  sum : Below (x.sum.value Z) p.sum (x.len * err x.len (1/(Z:ℝ)))
  weighted : ∃ t, Below (x.weighted.value Z) p.weighted t

theorem Valid.join_ok {Z : ℕ} (hz : 0 < Z) {x y : Block Digits} {p q : Block Pair}
    (l : Valid Z x p) (r : Valid Z y q) : Valid Z (join Z x y) (exactJoin p q) := by
  have po := l.last.pos.trans l.last.one
  have qm := r.last.pos.trans r.last.one
  have qs := r.sum.pos.trans r.sum.one
  have pmass : 0 ≤ q.last.mass := add_nonneg (r.last.zero.trans r.last.miss) qm
  have smass : 0 ≤ q.sum.mass := add_nonneg (r.sum.zero.trans r.sum.miss) qs
  constructor
  · simp only [join,Nat.cast_add]
    linarith [l.positive,r.positive]
  · simp only [exactJoin,join,l.length,r.length]
  · exact (mass_mul po qm).trans ((mul_le_mul l.unit r.unit pmass zero_le_one).trans_eq (one_mul _))
  · have hh := (mass_mul po qs).trans ((mul_le_mul l.unit r.total smass zero_le_one).trans_eq (one_mul _))
    simp only [exactJoin,join,Nat.cast_add]
    have hl := l.total
    unfold Pair.mass Pair.add at *
    linarith only [hl,hh]
  · simp only [join,exactJoin,Nat.cast_add]
    exact power_join l.last r.last l.unit r.unit (product_round hz _ _)
  · simp only [join,exactJoin,Nat.cast_add,value_add]
    exact sum_join l.last l.sum r.sum l.unit r.total (product_round hz _ _)
      (Nat.cast_nonneg _) r.positive (by positivity)
  · obtain ⟨a,ha⟩ := l.weighted
    obtain ⟨b,hb⟩ := r.weighted
    have mid := hb.add (r.sum.scale x.len)
    have h := l.last.mul mid l.unit le_rfl
    simp only [join,exactJoin,l.length,value_add]
    have r0 := product_round hz x.last (y.weighted.add (y.sum.scale x.len))
    rw [value_add,value_scale] at r0
    exact ⟨_,ha.add (r0.trans h)⟩

inductive Tree where
  | leaf
  | node (l r : Tree)

def Tree.exactAt (y : ℝ) : Tree → Block Pair
  | leaf => ⟨1,⟨1-y,y⟩,⟨1-y,y⟩,⟨0,0⟩⟩
  | node l r => exactJoin (l.exactAt y) (r.exactAt y)

def Tree.roundAt (Z d i : ℕ) : Tree → Block Digits
  | leaf => ⟨1,initial Z d i,initial Z d i,⟨0,0⟩⟩
  | node l r => join Z (l.roundAt Z d i) (r.roundAt Z d i)

theorem Tree.correct (t : Tree) {Z d i : ℕ} (hz : 0 < Z) (hd : 0 < d) (hi : i ≤ d) :
    Valid Z (t.roundAt Z d i) (t.exactAt ((i:ℝ)/d)) := by
  induction t with
  | node l r left right => exact Valid.join_ok hz left right
  | leaf =>
    simp only [roundAt,exactAt]
    constructor
    · simp
    · rfl
    · simp [Pair.mass]
    · simp [Pair.mass]
    · simpa only [Nat.cast_one] using initial_round hz hd hi
    · simpa only [Nat.cast_one,one_mul] using initial_round hz hd hi
    · refine ⟨0,?_⟩
      constructor <;> simp [Digits.value,Pair.mass]

/-- A consumer can keep either the miss coordinate or their sum. -/
theorem Below.ends (h : Below x p a) :
    (x.miss ≤ p.miss ∧ p.miss ≤ x.miss+a) ∧ (x.mass ≤ p.mass ∧ p.mass ≤ x.mass+a) := by
  have loss := h.loss
  have one := h.one
  unfold Pair.mass at *
  exact ⟨⟨h.miss,by linarith⟩,add_le_add h.miss one,by linarith⟩

theorem allowance {b r : ℕ} (hr : r ≤ b) (hb : b ≤ 6250) :
    r*(4*b-2)*10^11 < 2^72 := by
  have h := Nat.mul_le_mul (hr.trans hb) (Nat.sub_le_sub_right (Nat.mul_le_mul_left 4 hb) 2)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h) (by decide)

end
end RadiusBinaryBlocks
#print axioms RadiusBinaryBlocks.Tree.correct
#print axioms RadiusBinaryBlocks.allowance
