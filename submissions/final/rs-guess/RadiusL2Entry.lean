import RadiusL2Reward
import RadiusL2MaskPrice
import RadiusL2InterPrice

namespace RadiusL2.Numeric
open RadiusCollect RadiusShorten
noncomputable section

inductive Entry
  | interp (w : ℕ) (I : Inter)
  | cloud (w : ℕ) (C : Cloud)
  | mask (w : ℕ) (M : Mask) (ps : List Piece)

def Entry.valid : Entry → Bool
  | .interp _ I => decide (I.valid ∧ I.inside ≤ 0)
  | .cloud _ C => decide C.valid
  | .mask _ M ps => decide (M.valid ∧ 2 ≤ M.t) && joined M.t 0 ps

def Inter.pay (I : Inter) (p : Bool) (x y : ℕ) :=
  if p then divide (I.inside*S) x else divide (pairPay I.t x I.price) y
def Inter.fixed (I : Inter) := I.base+(I.t:ℤ)*1443457336
def Cloud.fixed (C : Cloud) := C.base+(-X*C.t*3341*101)/(10000:ℕ)

def Entry.value (N l h : ℕ) (p : Bool) (x y : ℕ) : Entry → ℤ
  | .interp w I => reward I.t N 65 w I.fixed (I.pay p x y)
  | .cloud w C => reward C.t N 83 w C.fixed (C.pay p x y)
  | .mask w M ps => reward M.t N 132 w M.base
      (maskPay ps p N l h x y M.t Mask.beta M.pair M.clip)

def Entry.sound (N l h : ℕ) (e : Entry) (T : Trial) : Prop :=
  Priced T ∧ T.N = N ∧
  (∀ z, point l ≤ z → z ≤ point h → T.active z) ∧
  ∀ p x y z, Cell x y z → (∀ w I, e = .interp w I → p = true → 0 < x) →
    amount (Entry.value N l h p x y e) ≤ T.payoff z (side p)

theorem Inter.fixed_le (I : Inter) : val I.fixed ≤ val I.base + I.t*bonus := by
  rw [fixed,val_add,val_mul]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg I.t)
  exact (show val 1443457336 = scaledLog 1443457336 by norm_num [val,scaledLog]).le.trans bonus_le

theorem Cloud.fixed_le (C : Cloud) :
    val C.fixed ≤ val C.base + -(val X*C.t*(3341*101/10000)) := by
  rw [fixed,val_add]
  apply add_le_add le_rfl
  have hu : (0:ℝ) < U := by norm_num [U]
  apply (div_le_iff₀ hu).mpr
  apply floor_le (by decide : 0 < 10000)
  unfold val
  push_cast
  apply le_of_eq
  field_simp

theorem Inter.pay_le {I : Inter} (ok : I.valid) (hp : I.inside ≤ 0) {p : Bool}
    {x y : ℕ} {z : ℝ} (c : Cell x y z) (pos : p = true → 0 < x) :
    amount (I.pay p x y) ≤ mix (side p) (pairGain (val I.price) I.t z) (val I.inside)/z := by
  cases p <;> simp only [pay,side,mix,Bool.false_eq_true,↓reduceIte,sub_zero,sub_self,
    zero_mul,one_mul,zero_add,add_zero]
  · exact c.pair _ (active (good ok)).1
  exact c.high (amount_base I.inside).le (val_np hp) (pos rfl)

theorem Mask.pay_le {M : Mask} (ok : M.valid) {N l h : ℕ} (hn : 0 < N)
    (hl : l ≤ D) (hh : h ≤ D) {ps : List Piece} (j : joined M.t 0 ps = true)
    {x y : ℕ} {z : ℝ} (c : Cell x y z) (p : Bool) :
    let f := trimSite M.t (val beta) (val M.pair) (val M.clip) (error N)
      (fun i => nextHit i (point l)) (fun i => nextHit i (point h)) (schedule ps)
    amount (maskPay ps p N l h x y M.t beta M.pair M.clip) ≤ mix (side p) (f z 0) (f z 1)/z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,a,b,_⟩ := ok
  have e := c.mask (p:=p) hn j hl hh (val_nn (by decide : 0 ≤ beta)) (val_nn a) (val_nn b)
  cases p <;> simpa only [side,mix,Bool.false_eq_true,↓reduceIte,sub_zero,sub_self,
    zero_mul,one_mul,zero_add,add_zero] using e

end
end RadiusL2.Numeric
