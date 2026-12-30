import RadiusAuxNatural
import RadiusAuxSign

namespace RadiusHistory.AuxDebit.Floor
open Finset
noncomputable section

def value (z : ℤ) := (z:ℝ) / M

def rounded (l h z n : ℕ) : Totals :=
  let v := totals M z n
  let d := natural l h n
  ⟨v.lowHit-d.subHit,v.highHit+d.addHit,v.lowMarks-d.subMarks,
    v.highMarks+d.addMarks,v.lowPairs-d.subPairs⟩

variable (C : Cell) {l h z n : ℕ}
structure EndBounds (C : Cell) (z n : ℕ) (v : Totals) : Prop where
  low : value v.lowHit ≤ hit n (x z)-C.subHit n
  high : hit n (x z)+C.addHit n ≤ value v.highHit
  small : value v.lowMarks ≤ marks n (x z)-C.subMarks n
  large : marks n (x z)+C.addMarks n ≤ value v.highMarks
  pair : value v.lowPairs ≤ pairs n (x z)-C.subPairs n

theorem rounded_bound (cl : C.l = x l) (ch : C.h = x h)
    (pl : 0 < l) (lh : l ≤ h) (hm : h ≤ M) (size : n < 32768)
    (endpt : z = l ∨ z = h) : EndBounds C z n (rounded l h z n) := by
  obtain ⟨a,b,c,d,e⟩ := offsets_bound C cl ch pl lh hm size
  obtain ⟨A,B,F,G,H⟩ := enclose (by decide : 0 < M) (show z ≤ M by omega) (by omega) size
  constructor <;> simp only [rounded,natural_eq C cl ch pl lh hm size,value,Int.cast_sub,Int.cast_add,Int.cast_natCast,x,
    div_le_iff₀ mp,le_div_iff₀ mp]
  · linarith only [a,A]
  · linarith only [b,B]
  · linarith only [c,F]
  · linarith only [d,G]
  · linarith only [e,H]

variable {ι : Type} (I : Finset ι) (q : ι → Trial) (a δ e s d : ℝ) (c b : ℕ)

def roundedScore (l h z : ℕ) :=
  let w := (∑ i ∈ I, (q i).left c)-(∑ i ∈ I, (q i).J)*s
  let r := fun t => rounded l h z (t-1)
  columns I q a δ e s d c b (value (r c).lowHit) (value (r b).highHit)
    (if 0 ≤ w then value (r c).lowMarks else value (r c).highMarks)
    (value (r b).lowMarks) (fun t => value (r t).lowPairs) (fun t => value (r t).lowMarks)

theorem score_bound (cl : C.l = x l) (ch : C.h = x h)
    (pl : 0 < l) (lh : l ≤ h) (hm : h ≤ M) (endpt : z = l ∨ z = h)
    (hc : c ≤ 32768) (hb : b ≤ 32768) (hs : 0 ≤ s)
    (bracket : c < b ∨ I = ∅)
    (ok : ∀ i ∈ I, (q i).Valid c b ∧ (q i).t ≤ 32768) :
    roundedScore I q a δ e s d c b l h z ≤ C.endpointScore I q a δ e s d c b (x z) := by
  rcases bracket with lt|rfl
  · have H (t : ℕ) (ht : t ≤ 32768) :=
      rounded_bound C cl ch pl lh hm (show t-1 < 32768 by omega) endpt
    unfold roundedScore Cell.endpointScore
    refine directed I q a δ e s d c b lt (fun i hi => (ok i hi).1) hs
      (H c hc).low (H b hb).high (H b hb).small ?_
      (fun i hi => (H _ (ok i hi).2).pair) (fun i hi => (H _ (ok i hi).2).small)
    unfold Cell.chosen
    split
    · exact mul_le_mul_of_nonneg_left (H c hc).small (by assumption)
    · exact mul_le_mul_of_nonpos_left (H c hc).large (by linarith)
  · simp [roundedScore,Cell.endpointScore,columns]

variable (v : Cell.Dual) (ρ : ℝ)

def point (l h z : ℕ) :=
  v.p*(4*ρ*(x l+x h-x z)/(x l+x h)^2-1) + v.y*(x z-a)
    + v.h*(value (rounded l h z (c-1)).lowHit-a)
    + v.l*(a-value (rounded l h z (b-1)).highHit)
    + roundedScore I q a δ e s d c b l h z

def initial (h : ℕ) :=
  let B := value (totals M h (b-1)).highHit
  v.p*(ρ/x h-1) + v.y*(0-a) + v.h*(0-a) + v.l*(a-B) +
    columns I q a δ d 0 d c b 0 B 0 0 (fun _ => 0) (fun _ => 0)

def signs (l h : ℕ) :=
  if l = 0 then 0 < initial I q a δ d c b v ρ h
  else ∀ z, z = l ∨ z = h → 0 < point I q a δ e s d c b v ρ l h z

theorem signs_checked (lh : l < h) (hm : h ≤ M)
    (hc : c ≤ 32768) (hb : b ≤ 32768) (hs : 0 ≤ s)
    (bracket : c < b ∨ I = ∅)
    (ok : ∀ i ∈ I, (q i).Valid c b ∧ (q i).t ≤ 32768)
    (flat : l = 0 → e = d ∧ s = 0)
    (test : signs I q a δ e s d c b v ρ l h)
    (lu : x l ≤ x h) (hu : x h ≤ 1) :
    Cell.Checked v ρ a c b I q δ d e s (x l) (x h) lu hu := by
  unfold Cell.Checked
  split
  · rename_i hl
    have pl : 0 < l := Nat.pos_of_ne_zero (fun eq => by simp [eq,x] at hl)
    rw [signs,ite_eq_right pl.ne'] at test
    let A : Cell := ⟨x l,x h,0,hl.le,lu,hu,le_rfl,zero_le_one⟩
    refine ⟨hs,?_⟩
    have both (k : ℕ) (hk : k = l ∨ k = h) :
        0 < A.atEnd v ρ a c b (x k) + A.endpointScore I q a δ e s d c b (x k) := by
      have low := (rounded_bound A rfl rfl pl lh.le hm (show c-1 < 32768 by omega) hk).low
      have high := (rounded_bound A rfl rfl pl lh.le hm (show b-1 < 32768 by omega) hk).high
      apply lt_of_lt_of_le (test k hk)
      apply add_le_add _ (score_bound A I q a δ e s d c b rfl rfl pl lh.le hm hk hc hb hs bracket ok)
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sub_le_sub_right low a) v.h0)) (mul_le_mul_of_nonneg_left (sub_le_sub_left high a) v.l0)
    intro z hz
    rcases hz with rfl|rfl
    · exact both l (.inl rfl)
    · exact both h (.inr rfl)
  · rename_i hl
    have hl0 : l = 0 := by
      by_contra h0
      have hp := Nat.pos_of_ne_zero h0
      exact hl (div_pos (by exact_mod_cast hp) mp)
    rw [signs,ite_eq_left hl0] at test
    refine ⟨(flat hl0).1,(flat hl0).2,?_⟩
    have B : hit (b-1) (x h) ≤ value (totals M h (b-1)).highHit := by
      apply (le_div_iff₀ mp).mpr
      rw [mul_comm]
      exact (enclose (by decide) hm (by omega) (by omega)).hitHi
    apply lt_of_lt_of_le test
    unfold initial Cell.origin
    apply add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left B a) v.l0))
    rcases bracket with lt|rfl
    · exact directed I q a δ d 0 d c b lt (fun i hi => (ok i hi).1) le_rfl
        le_rfl B le_rfl le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    · simp [columns]

end
end RadiusHistory.AuxDebit.Floor
#print axioms RadiusHistory.AuxDebit.Floor.signs_checked
