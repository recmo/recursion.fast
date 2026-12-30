/- Append after RadiusLog.lean and RadiusShorten.lean. -/
namespace RadiusShorten
open RadiusLog

structure Fraction where
  num : Nat
  den : Nat

def times (a b : Fraction) : Fraction := ⟨a.num*b.num,a.den*b.den⟩
def power (a : Fraction) (e : Nat) : Fraction := ⟨a.num^e,a.den^e⟩
def Pass (a : Fraction) := a.den ≤ a.num
def Shape (f : Nat → Fraction) :=
  (∀ i, 0 < (f i).num) ∧ (∀ i, 0 < (f i).den) ∧
  ∀ i, (f (i+2)).num*(f (i+1)).den * ((f i).num*(f (i+1)).den) ≤
    (f (i+1)).num*(f (i+2)).den * ((f (i+1)).num*(f i).den)

theorem Shape.interval {f : Nat → Fraction} (h : Shape f) {l v x}
    (a : Pass (f l)) (b : Pass (f v)) (lo : l ≤ x) (hi : x ≤ v) : Pass (f x) :=
  between (fun i => (f i).num) (fun i => (f i).den) l v h.1 h.2.1
    (fun i _ _ => h.2.2 i) a b x lo hi

theorem Shape.times {f g : Nat → Fraction} (hf : Shape f) (hg : Shape g) :
    Shape (fun i => RadiusShorten.times (f i) (g i)) := by
  refine ⟨fun i => Nat.mul_pos (hf.1 i) (hg.1 i),
    fun i => Nat.mul_pos (hf.2.1 i) (hg.2.1 i), ?_⟩
  intro i
  simp only [RadiusShorten.times]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ = _))
    (Nat.le_trans (Nat.mul_le_mul (hf.2.2 i) (hg.2.2 i)) (Nat.le_of_eq (by ac_rfl)))

theorem Shape.power {f : Nat → Fraction} (hf : Shape f) (e : Nat) :
    Shape (fun i => RadiusShorten.power (f i) e) := by
  refine ⟨fun i => Nat.pow_pos (hf.1 i), fun i => Nat.pow_pos (hf.2.1 i), ?_⟩
  intro i
  simpa only [RadiusShorten.power,Nat.mul_pow] using Nat.pow_le_pow_left (hf.2.2 i) e

theorem constant {a : Fraction} (ha : 0 < a.num) (hb : 0 < a.den) :
    Shape (fun _ => a) := ⟨fun _ => ha, fun _ => hb, fun _ => Nat.le_refl _⟩

theorem line (b : Nat) : Shape (fun i => ⟨1,2^(b*i)⟩) := by
  refine ⟨fun _ => Nat.zero_lt_one, fun _ => Nat.two_pow_pos _, ?_⟩
  intro i
  simp only [Nat.one_mul, ← Nat.pow_add, Nat.mul_succ]
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem fac_succ (n : Nat) : factorial (n+1) = factorial n * (n+1) := by
  change factorial n * (0+(n+1)) = _
  rw [Nat.zero_add]

theorem fac_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [fac_succ]; exact Nat.mul_pos ih (Nat.succ_pos _)

def choose (k c i : Nat) : Fraction :=
  ⟨factorial (k+i),factorial c * factorial (k+i-c)⟩

theorem choose_shape (k c : Nat) (hc : c ≤ k) : Shape (choose k c) := by
  refine ⟨fun i => fac_pos _, fun i => Nat.mul_pos (fac_pos _) (fac_pos _), ?_⟩
  intro i
  let n := k+i
  have hn : c ≤ n := by unfold n; omega
  have rat := ratio (n+1) c (by omega)
  let a := factorial n
  let b := factorial c * factorial (n-c)
  have h1 : choose k c (i+1) = ⟨a*(n+1), b*(n+1-c)⟩ := by
    unfold choose a b n
    rw [← Nat.add_assoc, fac_succ, show k+i+1-c = (k+i-c)+1 by omega,
      fac_succ, Nat.mul_assoc (factorial c)]
  have h2 : choose k c (i+2) =
      ⟨a*(n+1)*(n+2), b*(n+1-c)*(n+2-c)⟩ := by
    change choose k c (i+1+1) = _
    have step : choose k c (i+1+1) =
        ⟨(choose k c (i+1)).num*(n+2), (choose k c (i+1)).den*(n+2-c)⟩ := by
      unfold choose
      simp only [← Nat.add_assoc, fac_succ, show k+i+1+1-c = (k+i+1-c)+1 by omega,
        Nat.mul_assoc (factorial c)]
      rw [show n+2-c = k+i+1-c+1 by omega]
    rw [step,h1]
  rw [h2,h1,show choose k c i = ⟨a,b⟩ by rfl]
  change a*(n+1)*(n+2)*(b*(n+1-c))*(a*(b*(n+1-c))) ≤ a*(n+1)*(b*(n+1-c)*(n+2-c))*(a*(n+1)*b)
  have h := Nat.mul_le_mul_left (a*b*a*b*(n+1)*(n+1-c)) rat
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

def Priced (a : Fraction) (p : Nat) := Bound U a.num a.den p

theorem Priced.mul {a b : Fraction} {p q : Nat} (ha : Priced a p) (hb : Priced b q) :
    Priced (times a b) (p+q) := Bound.mul ha hb

theorem Priced.pow {a : Fraction} {p : Nat} (ha : Priced a p) (e : Nat) :
    Priced (power a e) (e*p) := by
  unfold Priced Bound at *
  simp only [power]
  have h := Nat.pow_le_pow_left ha e
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm e p, Nat.mul_comm e U]
  exact h

def pricedLine (a : Fraction) (loss cost beta i : Nat) :=
  times (times a ⟨2^loss,2^cost⟩) ⟨1,2^(beta*i)⟩

theorem pricedLine_shape {f : Nat → Fraction} (h : Shape f) (loss cost beta : Nat) :
    Shape (fun i => pricedLine (f i) loss cost beta i) :=
  (h.times (constant (a := ⟨2^loss,2^cost⟩) (Nat.two_pow_pos _) (Nat.two_pow_pos _))).times
    (line beta)

theorem Priced.pass {a : Fraction} {p loss cost beta i : Nat} (ha : Priced a p)
    (bill : U*(beta*i) + U*cost ≤ p + U*loss) :
    Pass (power (pricedLine a loss cost beta i) U) := by
  unfold Priced Bound at ha
  simp only [Pass,power,pricedLine,times,Nat.mul_one,Nat.mul_pow,← Nat.pow_mul]
  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm cost U, Nat.mul_comm (beta*i) U,
      Nat.add_comm (U*cost), Nat.mul_comm loss U, Nat.mul_comm (a.den^U)]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) bill))
  rw [Nat.pow_add, Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ ha

def Sound (p : Params) :=
  ∀ a b price, p.check a b price = true → Bound U a b price

theorem soundTables (k : Nat) (rows : List Aux) {u v w : Nat}
    (valid : validTables u v w = true) : Sound ⟨k,rows,check u v w⟩ :=
  fun _ _ _ h => check_sound valid h

theorem pricedChoose {p : Params} {c x price : Nat} (sound : Sound p)
    (ok : binom p (p.k+x) c price = true) : Priced (choose p.k c x) price := by
  unfold binom at ok
  rw [fact_ok,fact_ok,fact_ok] at ok
  exact sound _ _ _ ok

def plain (k loss beta i : Nat) :=
  pricedLine (power (choose k k i) U) (loss*U) 0 beta i

theorem ordinary {p : Params} {v price loss beta x : Nat} (sound : Sound p)
    (ok : binom p (p.k+v) p.k price = true)
    (bill : beta*v ≤ price+loss*U) (hx : x ≤ v) :
    Pass (plain p.k loss beta x) := by
  have shape := pricedLine_shape ((choose_shape p.k p.k (Nat.le_refl _)).power U) (loss*U) 0 beta
  apply shape.interval (l := 0) (v := v) _ _ (Nat.zero_le _) hx
  · simp only [Pass,pricedLine,times,power,choose,Nat.add_zero,Nat.sub_self,Nat.mul_zero,
      Nat.pow_zero,Nat.mul_one,show factorial 0 = 1 by rfl]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  · have right := pricedChoose sound ok
    unfold Priced Bound at right
    simp only [Pass,pricedLine,times,power,Nat.mul_one,Nat.pow_zero]
    rw [Nat.mul_comm]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) bill))
    rw [Nat.pow_add,Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ right

def biased (a b : Nat) : Fraction := ⟨Nat.shiftLeft a 64,b⟩

def adjusted (k c : Nat) (gain : Fraction) (x : Nat) :=
  times (choose k c x) (power gain c)

def mix (k t : Nat) (row : Aux) (oddsInv : Fraction) (x : Nat) :=
  let j := row.j
  let h := k*U-t*j
  let left := adjusted k k (biased (k*U) h) x
  let right := times (times (choose k (k-j) x) (power oddsInv j))
    (power (biased ((k-j)*U) h) (k-j))
  times (power left (U-t)) (power right t)

def charge (k t : Nat) (row : Aux) :=
  (U-t)*555 + t*row.bits + 64*U*k

def shortened (k t loss beta : Nat) (row : Aux) (inv : Fraction) (x : Nat) :=
  pricedLine (mix k t row inv x) (loss*U) (charge k t row) beta x

theorem mix_shape {k t : Nat} {row : Aux} {inv : Fraction}
    (ht : t ≤ U) (hj : row.j < k) (hin : 0 < inv.num) (hid : 0 < inv.den) :
    Shape (mix k t row inv) := by
  have up : 0 < U := by decide
  have hh : 0 < k*U-t*row.j := by
    apply Nat.sub_pos_of_lt
    rw [Nat.mul_comm t]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ ht) (Nat.mul_lt_mul_of_pos_right hj up)
  have fixed (c : Nat) (hc : 0 < c) :
      Shape (fun _ => biased (c*U) (k*U-t*row.j)) := by
    apply constant _ hh
    change 0 < (c*U) <<< 64
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_pos (Nat.mul_pos hc up) (Nat.two_pow_pos _)
  have l := (choose_shape k k (Nat.le_refl _)).times ((fixed k (by omega)).power k)
  have r := ((choose_shape k (k-row.j) (Nat.sub_le _ _)).times
    ((constant hin hid).power row.j)).times ((fixed (k-row.j) (by omega)).power (k-row.j))
  exact (l.power (U-t)).times (r.power t)

theorem aux_endpoint {p : Params} {t inv loss beta x a b : Nat}
    {row : Aux} {g : Gain} {oddsInv : Fraction}
    (sound : Sound p) (odds : Priced oddsInv inv)
    (gain : gainOK p t row g = true)
    (ha : binom p (p.k+x) p.k a = true)
    (hb : binom p (p.k+x) (p.k-row.j) b = true)
    (ok : endpoint p.k t inv loss beta row g x a b = true) :
    Pass (shortened p.k t loss beta row oddsInv x) := by
  simp only [gainOK,Bool.and_eq_true] at gain
  let h := p.k*U-t*row.j
  have gl : Priced (biased (p.k*U) h) g.left := sound _ _ _ gain.1.2
  have gr : Priced (biased ((p.k-row.j)*U) h) g.right := sound _ _ _ gain.2
  have l := (pricedChoose sound ha).mul (gl.pow p.k)
  have r := ((pricedChoose sound hb).mul (odds.pow row.j)).mul (gr.pow (p.k-row.j))
  have price := (l.pow (U-t)).mul (r.pow t)
  apply Nat.le_of_not_gt
  intro bad
  apply Nat.not_lt_of_ge (price.pass (loss := loss*U) (cost := charge p.k t row)
    (beta := beta) (i := x) _) (Nat.pow_lt_pow_left bad (by decide : U ≠ 0))
  simp only [endpoint,Nat.ble_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq] at ok
  unfold charge
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc U beta,Nat.mul_comm U (loss*U)]
  simpa only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc,Nat.add_assoc] using ok

def Credit (p : Params) (t loss beta : Nat) (oddsInv : Fraction) (x : Nat) :=
  Pass (plain p.k loss beta x) ∨
  ∃ row ∈ p.rows, 0 < row.j ∧ row.j < p.k ∧ row.gap ≤ x ∧
    Pass (shortened p.k t loss beta row oddsInv x)

theorem route_sound {p : Params} {t inv loss beta : Nat} {oddsInv : Fraction}
    (sound : Sound p) (ht : t ≤ U)
    (hin : 0 < oddsInv.num) (hid : 0 < oddsInv.den) (odds : Priced oddsInv inv)
    (r : Route) (ok : routeOK p t inv loss beta r = true)
    (x : Nat) (hx : x ≤ r.stop) : Credit p t loss beta oddsInv x := by
  apply cover p t inv loss beta (Credit p t loss beta oddsInv) _ _ r ok x hx
  · intro v a checked bill i hi
    exact .inl (ordinary sound checked bill hi)
  · intro row g v a b c d found gain ha hb hc hd hl hr i li iv
    have hg := gain
    simp only [gainOK,Bool.and_eq_true,Nat.blt_eq] at hg
    have hj := hg.1.1.2
    have shape := pricedLine_shape (mix_shape ht hj hin hid) (loss*U) (charge p.k t row) beta
    exact .inr ⟨row,List.mem_of_getElem? found,hg.1.1.1,hj,li,
      shape.interval (aux_endpoint sound odds gain ha hb hl)
        (aux_endpoint sound odds gain hc hd hr) li iv⟩

end RadiusShorten
