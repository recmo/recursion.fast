import RadiusL2FastBern

namespace RadiusL2.Fast
open RadiusCollect RadiusShorten Finset
noncomputable section

def pair (p : ℝ) (k : ℕ) := p*(if 2 ≤ k then 1 else 0) +
  ∑ i ∈ Ico 2 17, slope 2 (i+1)*(if i+1 ≤ k then 1 else 0)

theorem d_pair (p : ℝ) (c : ℕ) :
    Δ (pair p) c = (if c = 1 then p else 0) +
      (if c ∈ Ico 2 17 then slope 2 (c+1) else 0) := by
  have e (i : ℕ) : (if i+1 ≤ c+1 then (1:ℝ) else 0)-(if i+1 ≤ c then 1 else 0)
      = if i = c then 1 else 0 := by split_ifs <;> first | omega | norm_num
  unfold Δ pair
  rw [add_sub_add_comm,← mul_sub,e 1,← sum_sub_distrib]
  simp only [← mul_sub,e]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,eq_comm]

theorem dd_pair {p : ℝ} (hp : 2 ≤ p) (c : ℕ) :
    Δ (Δ (pair p)) c ≤ if c = 0 then p else 0 := by
  rw [Δ,d_pair,d_pair]
  have e : slope 2 3 ≤ 2 := by
    have h := (bits_le (show (0:ℝ)<3 by norm_num) (by norm_num : (0:ℝ)<2^2)).mpr
      (by norm_num)
    rw [bits_pow,bits_two] at h
    norm_num [slope] at h ⊢
    exact h
  have f : 0 ≤ slope 2 17 := by
    rw [← bits_one,slope,bits_le (by norm_num) (by norm_num)]
    norm_num
  by_cases z : c = 0
  · subst c; norm_num
  by_cases o : c = 1
  · subst c; norm_num; linarith
  by_cases j : c = 16
  · subst c; norm_num; exact f
  by_cases a : c < 16
  · have g := drop_nonneg (by omega : 2 < c+1)
    unfold drop at g
    simp only [mem_Ico,ite_eq_right z,ite_eq_right o]
    split_ifs <;> first | omega | linarith only [g]
  simp [mem_Ico,show ¬c < 17 by omega,show ¬c+1 < 17 by omega,z,o]

structure Segment where
  x : ℝ
  y : ℝ
  u : ℝ
  hx : 0 < x
  xy : x ≤ y
  hy : y ≤ 1
  hu : 0 ≤ u
  hv : u ≤ 1

namespace Segment
variable (s : Segment)

def mix (a b : ℝ) := (1-s.u)*a+s.u*b
def z := s.mix s.x s.y
def err := (s.y-s.x)^2/8

def Good (f : ℝ → ℝ) (C : ℝ) := s.mix (f s.x) (f s.y) - f s.z ≤ s.err*C

theorem mem {x : ℝ} (h : x ∈ Set.Icc s.x s.y) : x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨s.hx.le.trans h.1,h.2.trans s.hy⟩

theorem chord {f g h : ℝ → ℝ} (d : Twice f g h) {C : ℝ}
    (hc : 0 ≤ C) (bound : ∀ x ∈ Set.Icc s.x s.y, h x ≤ C) : s.Good f C := by
  have E := lower_chord d s.xy s.hu s.hv (show 0 ≤ C/2 by positivity)
    (fun x hx => by linarith only [bound x hx])
  unfold Good z mix err
  unfold RadiusChord.mix at E
  linarith only [E]

theorem pair_good (n : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    s.Good (pairGain p n) (p * secondMass n s.x) := by
  have eq : pairGain p n = mean (pair p) n 0 := by
    funext y
    simpa only [pair,Nat.sub_zero,tail_two,pairGain] using! (mean_pair p n 0 y).symm
  rw [eq]
  have X := sub_nonneg.mpr (s.xy.trans s.hy)
  have P : 0 ≤ p := by linarith
  apply s.chord (twice (pair p) n 0) (by unfold secondMass; positivity)
  intro x hx
  have a := bound (dd_pair hp) (n-2) 0 (s.mem hx)
  rw [ite_eq_left rfl] at a
  have b := pow_le_pow_left₀ (sub_nonneg.mpr (s.mem hx).2) (sub_le_sub_left hx.1 1) (n-2)
  have c := a.trans (mul_le_mul_of_nonneg_right b P)
  unfold secondMass
  linarith only [mul_le_mul_of_nonneg_left c
    (by positivity : 0 ≤ (n:ℝ)*(n-1:ℕ))]

end Segment
end
end RadiusL2.Fast
