import RadiusCost

namespace RadiusChord
open Real
noncomputable section

def flip (f : Bool) (x : ℝ) := if f then 1-x else x
def shift (f : Bool) (a x z : ℝ) := if f then z+1-a-x else z

/-- Sufficient inequalities for a conditional mean M at site probability S. -/
structure Envelope (a η : ℝ) (D : ℕ) (S M : ℝ) : Prop where
  second : ∀ z, 0 ≤ gap a S z → (S-a)^2+η*S*(1-S) ≤ gap a S z ^ 2 → z ≤ M
  tilt : ∀ f r, 1 < r →
    flip f a - price D r (flip f a) * base r (flip f S) ^ D ≤ shift f a S M

theorem cross_real {a η x z y v : ℚ} (e : qcross a η x z y v = true) :
    cross a η x z y v := by
  simp only [qcross,decide_eq_true_eq] at e
  have h := (Rat.cast_le (K := ℝ)).mpr e
  push_cast at h
  exact h

theorem cast_flip (f : Bool) (x : ℚ) : (ratFlip f x : ℝ) = flip f x := by
  cases f <;> simp [ratFlip,flip]

theorem cast_shift (f : Bool) (a x z : ℚ) : (ratShift f a x z : ℝ) = shift f a x z := by
  cases f <;> simp [ratShift,shift]

theorem envelope_ok {s : Shape} {p : Piece} (hd : 0 < s.degree)
    (ok : endpoints s p = true) {t M : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1)
    (e : Envelope ((s.k:ℝ)/s.m) ((s.eta:ℝ)/1000) s.degree
      (mix t (coord p.l) (coord p.r)) M) :
    mix t (height p.u) (height p.v) ≤ M := by
  let a := (s.k:ℚ)/s.m
  let η := (s.eta:ℚ)/1000
  let x := coord p.l
  let y := coord p.r
  let z := height p.u
  let v := height p.v
  have ev : Envelope (a:ℝ) (η:ℝ) s.degree (mix t x y) M := by
    unfold a η
    push_cast
    exact e
  unfold endpoints at ok
  cases h : p.source with
  | second =>
    simp only [h,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨l,r⟩,ll⟩,lr⟩,rr⟩ := ok
    have left := (Rat.cast_le (K := ℝ)).mpr l
    have right := (Rat.cast_le (K := ℝ)).mpr r
    have left' : 0 ≤ gap a x z := by unfold gap a; push_cast at *; exact left
    have right' : 0 ≤ gap a y v := by unfold gap a; push_cast at *; exact right
    have paid := interpolate left' right' (cross_real ll) (cross_real lr) (cross_real rr) lo hi
    exact ev.second _ paid.1 paid.2
  | tilt f j n d top =>
    simp only [h,Bool.and_eq_true,decide_eq_true_eq,Nat.blt_eq,Nat.ble_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨hj,den⟩,hl⟩,hn⟩,cap⟩,left⟩,right⟩ := ok
    let r := (j:ℝ)/4
    have hr : 1 < r := by
      unfold r
      rw [lt_div_iff₀ (by norm_num),one_mul]
      exact_mod_cast hj
    have paid := ev.tilt f r hr
    have hc : price s.degree r (flip f a) ≤ (cost s.degree j top : ℝ) := by
      apply cost_bound _ hd hj den hl _ cap
      have hh := (Rat.cast_le (K := ℝ)).mpr hn
      simp only [Rat.cast_mul,cast_flip,Rat.cast_div,Rat.cast_natCast] at hh
      unfold a; push_cast
      exact hh
    obtain ⟨cx,l⟩ := power_bound left
    obtain ⟨cy,rgt⟩ := power_bound right
    simp only [cast_flip,cast_shift] at cx l cy rgt
    have hp : 0 ≤ price s.degree r (flip f a) := by
      have pos := log_pos hr
      unfold price
      positivity
    have c := interpolate_power cx cy hp
      (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right hc (pow_nonneg cx _)) _) l)
      (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right hc (pow_nonneg cy _)) _) rgt)
      lo hi
    have eq : mix t (flip f x) (flip f y) = flip f (mix t x y) := by
      cases f <;> simp [flip,mix]; ring
    change mix t (shift f a x z) (shift f a y v) +
      price s.degree r (flip f a) * base r (mix t (flip f x) (flip f y)) ^ s.degree ≤ flip f a at c
    rw [eq] at c
    change mix t z v ≤ M
    cases f <;> simp only [shift,Bool.false_eq_true,ite_true,ite_false,mix] at c paid ⊢ <;>
      linarith only [c,paid]


def decode (q : Row) (x : ℝ) :=
  Q q.c q.b q.h (x*2^20) / (10^7*2^40) - 6

def Certified (s : Shape) (rows : List Row) :=
  ∀ S M : ℝ, 0 ≤ S → S ≤ 1 →
    Envelope ((s.k:ℝ)/s.m) ((s.eta:ℝ)/1000) s.degree S M →
    ∀ q ∈ rows, decode q S ≤ M

theorem certify {s : Shape} {rows : List Row} {ps : List Piece} (hd : 0 < s.degree)
    (bounds : ps.all (endpoints s) = true) (cover : Dominates rows 1048576 ps) :
    Certified s rows := by
  intro S M lo hi e q hq
  have good (p : Piece) (hp : p ∈ ps) :
      Supports (S*2^20) ((M+6)*(10^7*2^40)) p := by
    intro t l r eq
    have same : mix t (coord p.l) (coord p.r) = S := by
      unfold mix coord
      push_cast
      linarith
    have h := envelope_ok hd (List.all_eq_true.mp bounds p hp) l r (same.symm ▸ e : Envelope
      ((s.k:ℝ)/s.m) ((s.eta:ℝ)/1000) s.degree (mix t (coord p.l) (coord p.r)) M)
    unfold mix height at h
    push_cast at h
    linarith only [h]
  have upper : S*2^20 ≤ ((1048576:ℕ):ℝ) := by norm_num; linarith
  unfold decode
  rw [sub_le_iff_le_add,div_le_iff₀ (by norm_num)]
  exact cover _ _ (by positivity) upper good q hq

end
end RadiusChord
#print axioms RadiusChord.certify
