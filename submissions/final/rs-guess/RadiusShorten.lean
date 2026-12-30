/- This fragment follows RadiusLog.lean in the generated witness module. -/
namespace RadiusShorten

structure Aux where
  gap : Nat
  j : Nat
  bits : Nat

structure Gain where
  index : Nat
  left : Nat
  right : Nat

inductive Route where
  | base (stop ordinary : Nat)
  | step (prev : Route) (stop : Nat) (gain : Gain) (a b c d : Nat)

def Route.stop : Route → Nat
  | .base x _ => x
  | .step _ x _ _ _ _ _ => x

def block (x n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun i a => Nat.mul a (Nat.add x (Nat.succ i))) n

def blocks (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1
    (fun i a => Nat.mul a (block (Nat.mul i 256) 256)) n

def fact (n : Nat) : Nat :=
  let q := Nat.div n 256
  Nat.mul (blocks q) (block (Nat.mul q 256) (Nat.mod n 256))

def U : Nat := 16777216

structure Params where
  k : Nat
  rows : List Aux
  check : Nat → Nat → Nat → Bool

def binom (p : Params) (n k price : Nat) : Bool :=
  p.check (fact n) (Nat.mul (fact k) (fact (Nat.sub n k))) price

def gainOK (p : Params) (t : Nat) (row : Aux) (g : Gain) : Bool :=
  let h := p.k*U - t*row.j
  Nat.blt 0 row.j && Nat.blt row.j p.k &&
  p.check (Nat.shiftLeft (p.k*U) 64) h g.left &&
  p.check (Nat.shiftLeft ((p.k-row.j)*U) 64) h g.right

-- Primitive arithmetic and a direct fold keep repeated kernel reduction small.
section
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
def endpoint (k t inv loss beta : Nat) (row : Aux) (g : Gain) (x old short : Nat) : Bool :=
  let j := row.j
  let bill := U *ₙ beta *ₙ x +ₙ (U -ₙ t) *ₙ (555 *ₙ U) +ₙ t *ₙ (row.bits *ₙ U) +ₙ 64 *ₙ U *ₙ k *ₙ U
  let credit := (U -ₙ t) *ₙ (old +ₙ k *ₙ g.left) +ₙ
    t *ₙ (short +ₙ j *ₙ inv +ₙ (k -ₙ j) *ₙ g.right) +ₙ loss *ₙ U *ₙ U
  Nat.ble bill credit

noncomputable def routeOK (p : Params) (t inv loss beta : Nat) : Route → Bool :=
  Route.rec (motive := fun _ => Bool) (fun x ordinary =>
    binom p (p.k +ₙ x) p.k ordinary && Nat.ble (beta *ₙ x) (ordinary +ₙ loss *ₙ U)
  ) (fun prev v g a b c d earlier =>
    match p.rows[g.index]? with
    | none => false
    | some row =>
      let l := row.gap
      let k := p.k
      Nat.beq prev.stop l && Nat.blt l v && gainOK p t row g &&
      binom p (k +ₙ l) k a && binom p (k +ₙ l) (k -ₙ row.j) b &&
      binom p (k +ₙ v) k c && binom p (k +ₙ v) (k -ₙ row.j) d &&
      endpoint k t inv loss beta row g l a b &&
      endpoint k t inv loss beta row g v c d &&
      earlier)

end

def factorial (n : Nat) : Nat := block 0 n

theorem block_append (x n : Nat) :
    factorial x * block x n = factorial (x+n) := by
  induction n with
  | zero => exact Nat.mul_one _
  | succ n ih =>
    change factorial x * (block x n * (x+n.succ)) =
      factorial (x+n) * (0+(x+n).succ)
    rw [← Nat.mul_assoc, ih, Nat.zero_add, Nat.add_succ]

theorem blocks_ok (n : Nat) : blocks n = factorial (n*256) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change blocks n * block (n*256) 256 = factorial (n.succ*256)
    rw [ih, block_append, Nat.succ_mul]

theorem fact_ok (n : Nat) : fact n = factorial n := by
  change blocks (n/256) * block (n/256*256) (n%256) = _
  rw [blocks_ok, block_append, Nat.mul_comm, Nat.div_add_mod]

theorem ratio (n c : Nat) (hc : c ≤ n) :
    (n+1)*(n-c) ≤ n*(n+1-c) := by
  rw [show n+1-c = n-c+1 by omega, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
  omega

/-- A drop in a positive rational sequence propagates when the successive
ratios are nonincreasing. The test compares consecutive terms by cross products. -/
theorem between (a b : Nat → Nat) (l h : Nat)
    (pa : ∀ i, 0 < a i) (pos : ∀ i, 0 < b i)
    (decreasing : ∀ i, l ≤ i → i+2 ≤ h →
      a (i+2)*b (i+1) * (a i*b (i+1)) ≤ a (i+1)*b (i+2) * (a (i+1)*b i))
    (left : b l ≤ a l) (right : b h ≤ a h) (x : Nat) (lx : l ≤ x) (xh : x ≤ h) :
    b x ≤ a x := by
  let falls := fun i => a (i+1)*b i < a i*b (i+1)
  have last : ∀ i, l ≤ i → i+1 ≤ h → falls i → b (i+1) ≤ a (i+1) := by
    intro i li hi
    generalize he : h-(i+1) = n
    induction n generalizing i with
    | zero => rw [show i+1 = h by omega]; exact fun _ => right
    | succ n ih =>
      intro down
      by_cases good : b (i+1) ≤ a (i+1)
      · exact good
      have step := decreasing i li (by omega)
      have next : falls (i+1) :=
        Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt step
          (Nat.mul_lt_mul_of_pos_left down (Nat.mul_pos (pa (i+1)) (pos (i+2)))))
      have ok := ih (i+1) (by omega) (by omega) (by omega) next
      exact False.elim (Nat.not_lt_of_ge
        (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_not_ge good))
          (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (Nat.mul_le_mul_right _ ok))) next)
  induction x with
  | zero => rw [show 0 = l by omega]; exact left
  | succ i ih =>
    by_cases eq : i+1 = l
    · rw [eq]; exact left
    by_cases good : b (i+1) ≤ a (i+1)
    · exact good
    apply last i (by omega) xh
    have prev := ih (by omega) (by omega)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge good) (pos i))
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (Nat.mul_le_mul_right _ prev))

theorem cover (p : Params) (t inv loss beta : Nat) (P : Nat → Prop)
    (base : ∀ v a, binom p (p.k+v) p.k a = true →
      beta*v ≤ a + loss*U → ∀ x, x ≤ v → P x)
    (step : ∀ (row : Aux) (g : Gain) v a b c d,
      p.rows[g.index]? = some row → gainOK p t row g = true →
      binom p (p.k+row.gap) p.k a = true →
      binom p (p.k+row.gap) (p.k-row.j) b = true →
      binom p (p.k+v) p.k c = true →
      binom p (p.k+v) (p.k-row.j) d = true →
      endpoint p.k t inv loss beta row g row.gap a b = true →
      endpoint p.k t inv loss beta row g v c d = true →
      ∀ x, row.gap ≤ x → x ≤ v → P x)
    (r : Route) (ok : routeOK p t inv loss beta r = true)
    (x : Nat) (hx : x ≤ r.stop) : P x := by
  induction r with
  | base v a =>
    simp only [routeOK, Bool.and_eq_true, Nat.ble_eq] at ok
    exact base v a ok.1 ok.2 x hx
  | step prev v g a b c d ih =>
    simp only [routeOK] at ok
    split at ok
    · contradiction
    · rename_i row found
      simp only [Bool.and_eq_true, Nat.beq_eq] at ok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨eq,_⟩,hg⟩,ha⟩,hb⟩,hc⟩,hd⟩,hl⟩,hr⟩,hp⟩ := ok
      by_cases h : x ≤ prev.stop
      · exact ih hp h
      · exact step row g v a b c d found hg ha hb hc hd hl hr x (by omega) hx

end RadiusShorten
