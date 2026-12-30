import RadiusAuxSign

namespace RadiusHistory.AuxDebit
open Finset
noncomputable section

theorem hit_next (n : ℕ) (x : ℝ) :
    hit (n+1) x = (1-x)*hit n x + x*(1-power (n+1) x) := by
  simp only [hit,power,pow_succ,Nat.cast_succ]
  ring

theorem hit_increasing (n : ℕ) {x u : ℝ} (hx : 0 ≤ x) (le : x ≤ u) (hu : u ≤ 1) :
    hit n x ≤ hit n u := by
  induction n with
  | zero => simp [hit,power]
  | succ n ih =>
    rw [hit_next,hit_next]
    have hn := sub_nonneg.mpr hu
    have gap : hit n u ≤ 1-power (n+1) u := by
      unfold hit power
      rw [pow_succ]
      have h := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ n+1 by positivity)
        (hx.trans le)) (pow_nonneg hn n)
      linarith only [h]
    have hp : power (n+1) u ≤ power (n+1) x :=
      pow_le_pow_left₀ hn (sub_le_sub_left le _) _
    linarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (le.trans hu)),
      mul_le_mul_of_nonneg_left hp hx, mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr gap)]

theorem origin_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ hit n x := by
  simpa [hit,power] using hit_increasing n le_rfl hx hx1

theorem marks_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ marks n x := by
  induction n with
  | zero => simp [marks,geom,power]
  | succ n ih =>
    have step : marks (n+1) x = marks n x + hit n x := by
      simp only [marks,geom,power,hit,sum_range_succ,pow_succ,Nat.cast_succ]
      ring
    rw [step]
    exact add_nonneg ih (origin_nonneg n hx hx1)

namespace Cell

variable (v : Dual) (ρ a : ℝ) (c b : ℕ)
variable {ι : Type} (I : Finset ι) (q : ι → Trial) (δ d : ℝ)

def origin (u : ℝ) :=
  v.p*(ρ/u-1) + v.y*(0-a) + v.h*(0-a) + v.l*(a-hit (b-1) u) +
    columns I q a δ d 0 d c b 0 (hit (b-1) u) 0 0 (fun _ => 0) (fun _ => 0)

theorem origin_positive (pos : 0 ≤ ρ) (hy : 0 ≤ v.y) (bracket : c < b ∨ I = ∅)
    (ok : ∀ i ∈ I, (q i).Valid c b) {x u : ℝ} (hx : 0 < x) (le : x ≤ u) (hu : u ≤ 1)
    (checked : 0 < origin v ρ a c b I q δ d u) :
    0 < atSite v ρ a c b x + actualScore I q a δ d 0 d c b x := by
  have hh (n : ℕ) := origin_nonneg n hx.le (le.trans hu)
  have hm (n : ℕ) := marks_nonneg n hx.le (le.trans hu)
  have hb := hit_increasing (b-1) hx.le le hu
  apply lt_of_lt_of_le checked
  unfold origin atSite actualScore
  apply add_le_add
  · exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (sub_le_sub_right
        (div_le_div_of_nonneg_left pos hx le) _) v.p0)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.le _) hy))
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (hh _) _) v.h0))
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) v.l0)
  rcases bracket with lt|rfl
  · refine directed I q a δ d 0 d c b lt ok le_rfl (hh _) hb (hm _) ?_ ?_ (fun _ _ => hm _)
    · have h : 0 ≤ ∑ i ∈ I, (q i).left c := by
        apply sum_nonneg
        intro i hi
        unfold Trial.left
        split
        · exact (ok i hi).2.2.2.1
        · exact le_rfl
      simp only [mul_zero,sub_zero]
      exact mul_nonneg h (hm _)
    · intro i _
      rw [pair_eq _ _ hx]
      exact div_nonneg (hh _) hx.le
  · simp [columns]

/-- A trial interval only stores endpoints. Its interpolation coordinate
can be chosen after the frequency is known. -/
def move (C : Cell) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : Cell :=
  { C with θ := t, low := lo, high := hi }

theorem on_interval (C : Cell) (pl : 0 < C.l) (e s : ℝ) (hs : 0 ≤ s)
    (pos : 0 ≤ ρ) (bracket : c < b ∨ I = ∅) (ok : ∀ i ∈ I, (q i).Valid c b)
    (ends : ∀ z, z = C.l ∨ z = C.h →
      0 < C.atEnd v ρ a c b z + C.endpointScore I q a δ e s d c b z)
    {x : ℝ} (low : C.l ≤ x) (high : x ≤ C.h) :
    0 < atSite v ρ a c b x + actualScore I q a δ e s d c b x := by
  obtain ⟨t,lo,hi,hx⟩ : ∃ t : ℝ, ∃ lo : 0 ≤ t, ∃ hi : t ≤ 1, (C.move t lo hi).y = x := by
    rcases C.order.eq_or_lt with he|hl
    · exact ⟨0, le_rfl, zero_le_one, by simp [move,y,RadiusChord.mix,low.antisymm (high.trans he.ge)]⟩
    have hp := sub_pos.mpr hl
    refine ⟨(x-C.l)/(C.h-C.l), div_nonneg (sub_nonneg.mpr low) hp.le,
      (div_le_one hp).mpr (sub_le_sub_right high _), ?_⟩
    simp only [move,y,RadiusChord.mix]
    field_simp
    ring
  let A := C.move t lo hi
  have prices (z : ℝ) : A.price z = C.price z := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => rw [price,price,ih]; rfl
  rw [← hx]
  apply positive A v ρ a c b I q δ e s d pl pos bracket ok hs
  intro z hz
  have h := ends z hz
  simp only [atEnd,endpointScore,chosen,subHit,addHit,subMarks,addMarks,subPairs,
    sumPrice,prices] at h ⊢
  exact h

/-- The witness chooses one early line and a set of late slopes per
interval. The first interval uses the constant early debit. -/
def Checked (e s l u : ℝ) (lu : l ≤ u) (hu : u ≤ 1) : Prop :=
  if hl : 0 < l then
    let A : Cell := ⟨l,u,0,hl.le,lu,hu,le_rfl,zero_le_one⟩
    0 ≤ s ∧ ∀ z, z = l ∨ z = u →
      0 < A.atEnd v ρ a c b z + A.endpointScore I q a δ e s d c b z
  else e = d ∧ s = 0 ∧ 0 < origin v ρ a c b I q δ d u

theorem checked_positive (pos : 0 ≤ ρ) (hy : 0 ≤ v.y) (bracket : c < b ∨ I = ∅)
    (ok : ∀ i ∈ I, (q i).Valid c b) {e s l u x : ℝ} {lu : l ≤ u} {hu : u ≤ 1}
    (checked : Checked v ρ a c b I q δ d e s l u lu hu)
    (hx : 0 < x) (low : l ≤ x) (high : x ≤ u) :
    0 < atSite v ρ a c b x + actualScore I q a δ e s d c b x := by
  unfold Checked at checked
  split at checked
  · rename_i hl
    exact on_interval v ρ a c b I q δ d ⟨l,u,0,hl.le,lu,hu,le_rfl,zero_le_one⟩
      hl e s checked.1 pos bracket ok checked.2 low high
  · obtain ⟨rfl,rfl,h⟩ := checked
    exact origin_positive v ρ a c b I q δ e pos hy bracket ok hx high hu h

end Cell
end
end RadiusHistory.AuxDebit
#print axioms RadiusHistory.AuxDebit.Cell.checked_positive
