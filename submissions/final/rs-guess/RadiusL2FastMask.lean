import RadiusL2FastChord
import RadiusL2Fraction
import RadiusL2TrimScore

namespace RadiusL2.Fast.Segment
open RadiusCollect Finset
noncomputable section

variable (s : Segment)

theorem weighted {f g h : ℝ → ℝ} (d : Twice f g h) :
    Twice (fun x => x*f x) (fun x => f x+x*g x) (fun x => 2*g x+x*h x) := by
  constructor
  · intro x
    simpa using! (hasDerivAt_id' x).mul (d.first x)
  intro x
  convert (d.first x).add ((hasDerivAt_id' x).mul (d.second x)) using 1
  ring

theorem weighted_next (n : ℕ) :
    |s.mix (s.x*nextHit n s.x) (s.y*nextHit n s.y)-s.z*nextHit n s.z| ≤
      s.err*(3*n) := by
  have E (x) (hx : x ∈ Set.Icc s.x s.y) :
      0 ≤ x*secondMass n x ∧ x*secondMass n x ≤ n ∧
      0 ≤ x*thirdMass n x ∧ x*thirdMass n x ≤ 2*n := by
    obtain ⟨p,q⟩ := s.mem hx
    have X := sub_nonneg.mpr q
    have H := single_mass p q (n-1) 1
    rw [Nat.choose_one_right,Nat.sub_sub] at H
    have J := second_cap p q (n-1)
    unfold secondMass at J
    rw [Nat.sub_sub,Nat.sub_sub] at J
    unfold secondMass thirdMass
    exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α:=ℝ) n)],
      by positivity,by linarith only [mul_le_mul_of_nonneg_left J (Nat.cast_nonneg (α:=ℝ) n)]⟩
  apply abs_le.mpr
  constructor
  · have H := upper_chord (weighted (next_twice n)) s.xy s.hu s.hv
      (show 0 ≤ 3*(n:ℝ)/2 by positivity) (fun x hx => by
        obtain ⟨a,b,c,e⟩ := E x hx
        linarith)
    unfold mix z err
    unfold mix
    unfold RadiusChord.mix at H
    linarith
  apply s.chord (weighted (next_twice n)) (by positivity)
  intro x hx
  obtain ⟨a,b,c,e⟩ := E x hx
  linarith

theorem support {l v d : ℝ} (hl : l ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hd : 149/1000 ≤ d) (h err : ℝ) :
    ∃ m : ℝ, |m| ≤ 2 ∧ ∀ w, gain w 0 l h err d ≤ gain v 0 l h err d + m*(w-v) := by
  have dp : 0 < d := by linarith
  let L := max 0 (l-v)
  refine ⟨1/2+(ratio-2*(1-ratio)*v-2*ratio*L)/(4*d),?_,?_⟩
  · have Hl : L ≤ 1-v := max_le (by linarith) (by linarith)
    have H : 0 ≤ L := le_max_left _ _
    rw [abs_le]
    unfold ratio
    constructor <;> field_simp <;> linarith
  intro w
  have sq : max 0 (l-w)^2 ≤ (L-(w-v))^2 := by
    rcases le_total (l-w) 0 with a|a
    · rw [max_eq_left a,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    rw [max_eq_right a]
    exact pow_le_pow_left₀ a (by linarith only [show l-v ≤ L from le_max_right _ _]) 2
  rw [outside,outside]
  unfold clipped linear quad
  rw [show -1*w+l = l-w by ring, show -1*v+l = l-v by ring]
  unfold L at *
  unfold ratio
  field_simp
  linarith only [sq,sq_nonneg (w-v)]

theorem z_mem : s.z ∈ Set.Icc s.x s.y := by
  unfold z mix
  constructor <;> linarith only [mul_nonneg s.hu (sub_nonneg.mpr s.xy),
    mul_nonneg (sub_nonneg.mpr s.hv) (sub_nonneg.mpr s.xy)]

theorem gain_good {l d : ℝ} (hl : l ≤ 1) (hd : 149/1000 ≤ d) (h err : ℝ) (i : ℕ) :
    s.Good (fun x => x*gain (nextHit i x) 0 l h err d) (6*i) := by
  have a := s.mem s.z_mem
  obtain ⟨b,c⟩ := next_le i a
  obtain ⟨m,hm,H⟩ := support hl (Numeric.next_nn i a) (b.trans c) hd h err
  have k := mul_le_mul hm (s.weighted_next i) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at k
  have X := mul_le_mul_of_nonneg_left (H (nextHit i s.x))
    (mul_nonneg (sub_nonneg.mpr s.hv) s.hx.le)
  have Y := mul_le_mul_of_nonneg_left (H (nextHit i s.y)) (mul_nonneg s.hu (s.hx.le.trans s.xy))
  unfold Good mix
  replace k := (le_abs_self _).trans k
  unfold mix at k
  have Z : s.z = (1-s.u)*s.x+s.u*s.y := rfl
  linarith only [X,Y,k,congrArg (fun x => x*gain (nextHit i s.z) 0 l h err d) Z,
    congrArg (fun x => x*m*nextHit i s.z) Z]

theorem trim_good (n : ℕ) {b c r : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (e : ℝ) (l h d : ℕ → ℝ) (hl : ∀ i, l i ≤ 1) (hd : ∀ i, 149/1000 ≤ d i) :
    s.Good (fun x => trimSite n b c r e l h d x 0) ((c+2*b+3*r)*n*(n-1:ℕ)) := by
  have P (x) (hx : x ∈ Set.Icc s.x s.y) (m : ℕ) :
      0 ≤ secondMass m x ∧ secondMass m x ≤ (m:ℝ)*(m-1:ℕ) ∧ 0 ≤ thirdMass m x := by
    obtain ⟨p,q⟩ := s.mem hx
    have X := sub_nonneg.mpr q
    unfold secondMass thirdMass
    exact ⟨by positivity, mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ X (by linarith)),by positivity⟩
  have H := s.chord (next_twice n) (show (0:ℝ) ≤ n*(n-1:ℕ) by positivity)
    (fun x hx => by obtain ⟨_,u,v⟩ := P x hx n; linarith)
  have J := s.chord (weighted (first_twice (n-1))) (show (0:ℝ) ≤ 2*(n-1:ℕ) by positivity)
    (fun x hx => by
      obtain ⟨u,_,_⟩ := P x hx (n-1)
      obtain ⟨p,q⟩ := s.mem hx
      have j := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (n-1))
        (show (1-x)^(n-1-1) ≤ 1 from pow_le_one₀ (sub_nonneg.mpr q) (by linarith))
      linarith only [mul_nonneg p u,j])
  have K := sum_le_sum (s:=range n) (fun i _ => s.gain_good (hl i) (hd i) (h i) e i)
  unfold Good mix at *
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at K
  have A : 2*∑ i ∈ range n, (i:ℝ) = n*(n-1:ℕ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show 2*∑ i ∈ range n, i = n*(n-1) by
      rw [mul_comm,sum_range_id_mul_two])
  unfold trimSite starGain multimean
  linarith only [mul_le_mul_of_nonneg_left H hc,
    mul_le_mul_of_nonneg_left J (mul_nonneg hb (Nat.cast_nonneg n)),
    mul_le_mul_of_nonneg_left K hr,congrArg (fun x => s.err*r*x) A]

end
end RadiusL2.Fast.Segment
