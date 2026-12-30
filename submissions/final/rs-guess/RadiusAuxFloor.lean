import RadiusAuxPower

namespace RadiusHistory.AuxDebit.Floor
noncomputable section

/-- A positive exponent i pays for at most i-1 rounded products. -/
structure Bound (M : ℕ) (x : ℝ) (i a : ℕ) : Prop where
  lo : (a:ℝ) ≤ M*x
  hi : M*x+1 ≤ (a:ℝ)+i
  pos : 0 ≤ x
  cap : x ≤ 1

variable {M i j a b : ℕ} {x y : ℝ}

theorem product (hm : 0 < M) (hx : Bound M x i a) (hy : Bound M y j b) :
    Bound M (x*y) (i+j) (a*b/M) := by
  have pm : 0 < (M:ℝ) := by exact_mod_cast hm
  have low : (↑(a*b/M:ℕ):ℝ)*M ≤ (a:ℝ)*b := by
    exact_mod_cast Nat.div_mul_le_self (a*b) M
  have high : (a:ℝ)*b < (↑(a*b/M:ℕ)+1:ℝ)*M := by
    exact_mod_cast Nat.lt_mul_div_succ (a*b) hm |>.trans_eq (Nat.mul_comm _ _)
  have ex := sub_nonneg.mpr hx.lo
  have ey := sub_nonneg.mpr hy.lo
  have am : (a:ℝ) ≤ M := hx.lo.trans (mul_le_of_le_one_right pm.le hx.cap)
  refine ⟨?_,?_,mul_nonneg hx.pos hy.pos,(mul_le_of_le_one_left hy.pos hx.cap).trans hy.cap⟩
  · apply le_of_mul_le_mul_right _ pm
    nlinarith only [low,mul_le_mul hx.lo hy.lo (Nat.cast_nonneg b) (mul_nonneg pm.le hx.pos)]
  · rw [Nat.cast_add]
    apply le_of_mul_le_mul_right _ pm
    have e : (M*x-a)*y ≤ (i:ℝ)-1 :=
      (mul_le_of_le_one_right ex hy.cap).trans (by linarith only [hx.hi])
    have f : a*(M*y-b) ≤ M*((j:ℝ)-1) :=
      (mul_le_mul_of_nonneg_right am ey).trans (mul_le_mul_of_nonneg_left
        (by linarith only [hy.hi]) pm.le)
    nlinarith only [high,mul_le_mul_of_nonneg_right e pm.le,f]

def step (M z n v : ℕ) :=
  let sq := Nat.div (Nat.mul v v) M
  bif Nat.beq (Nat.mod n 2) 0 then sq else Nat.div (Nat.mul sq (Nat.sub M z)) M

def calcPow (M z k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => Nat.sub M z)
    (fun _ f n => bif Nat.ble n 1 then Nat.sub M z else step M z n (f (Nat.div n 2))) k

theorem calc_succ (M z k n : ℕ) : calcPow M z (k+1) n =
    if n ≤ 1 then M-z else step M z n (calcPow M z k (n/2)) := by
  change (bif Nat.ble n 1 then M-z else step M z n (calcPow M z k (n/2))) = _
  cases h : Nat.ble n 1 <;> simp [← Nat.ble_eq,h]

theorem step_eq (M z n v : ℕ) : step M z n v =
    if n%2=0 then v*v/M else v*v/M*(M-z)/M := by
  change (bif Nat.beq (n%2) 0 then v*v/M else v*v/M*(M-z)/M) = _
  cases h : Nat.beq (n%2) 0 <;> simp [← Nat.beq_eq,h]

theorem base (hm : 0 < M) {z : ℕ} (hz : z ≤ M) :
    Bound M (1-(z:ℝ)/M) 1 (M-z) := by
  have pm : 0 < (M:ℝ) := by exact_mod_cast hm
  have eq : ((M-z:ℕ):ℝ) = M*(1-(z:ℝ)/M) := by
    rw [Nat.cast_sub hz,mul_sub,mul_one,mul_div_cancel₀ _ pm.ne']
  exact ⟨eq.le,by rw [eq,Nat.cast_one],sub_nonneg.mpr ((div_le_one pm).mpr (by exact_mod_cast hz)),
    sub_le_self _ (by positivity)⟩

theorem correct (hm : 0 < M) {z : ℕ} (hz : z ≤ M)
    (k n : ℕ) (hn : 0 < n) (size : n < 2^(k+1)) :
    Bound M (power n ((z:ℝ)/M)) n (calcPow M z k n) := by
  induction k generalizing n with
  | zero =>
    have : n = 1 := by norm_num at size; omega
    simpa [this,power,calcPow,Nat.sub_eq] using base hm hz
  | succ k ih =>
    rw [calc_succ]
    split
    · rename_i h
      have : n = 1 := by omega
      simpa [this,power,Nat.sub_eq] using base hm hz
    · rename_i h
      have big : 1 < n := Nat.lt_of_not_ge h
      rw [pow_succ] at size
      have p := ih (n/2) (by omega) (by omega)
      have sq := product hm p p
      simp only [power,← pow_add] at sq
      rw [step_eq,power]
      split
      · rename_i ev
        rw [show n/2+n/2 = n by omega] at sq
        exact sq
      · rename_i odd
        have q := product hm sq (base hm hz)
        rw [← pow_succ, show n/2+n/2+1 = n by omega] at q
        exact q

def lower (M z n : ℕ) := if Nat.beq n 0 then M else calcPow M z 14 n

theorem enclosure (hm : 0 < M) {z n : ℕ} (hz : z ≤ M) (size : n < 32768) :
    (lower M z n:ℝ) ≤ M*power n ((z:ℝ)/M) ∧
    M*power n ((z:ℝ)/M) ≤ (↑(min M (lower M z n+n)):ℝ) := by
  by_cases h : n = 0
  · simp [h,lower,power]
  have p := correct hm hz 14 n (by omega) size
  simp only [lower,Nat.beq_eq,ite_eq_right h,Nat.cast_min,Nat.cast_add]
  exact ⟨p.lo,le_min (mul_le_of_le_one_right (Nat.cast_nonneg _) p.cap)
    (by linarith only [p.hi])⟩

end
end RadiusHistory.AuxDebit.Floor
#print axioms RadiusHistory.AuxDebit.Floor.enclosure
