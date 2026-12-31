import OpeningTrace76Digits
namespace Trial.Entry.Opening.Trace.Draw
open Packed674
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Machine
open Layer (firstBytes digitAt digit40 digits_inj first_get first_tail little_inj)
open Machine.Future (inside risk supported_sum)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

theorem more_mass (l : Layer) (S : Finset Nat) (n : Nat) (d : Digest) (ps : List Nat) :
    (more l (inside S) n d ps).risk * (2^256)^n ≤
      if inside S (ps.take (queries l)) then (capacity l S.card n ps.length : ℝ≥0) else 0 := by
  induction n generalizing d ps with
  | zero => simp only [more,risk,decide_eq_true_eq,pow_zero,mul_one,capacity,Nat.cast_one,le_refl]
  | succ n ih =>
    rw [more,risk,pow_succ _ n,mul_comm ((2^256 : ℝ≥0)^n),← mul_assoc,div_mul_cancel₀ _ (by norm_num),sum_mul]
    let r := min 6 ((queries l)-ps.length)
    let T := block l S r
    let C : ℝ≥0 := capacity l S.card n (ps.length+6)
    have step (b : Digest) :
        (more l (inside S) n b (ps ++ positions l ⟨b.toArray⟩ 6)).risk * (2^256)^n ≤
        if inside S (ps.take (queries l)) ∧ b ∈ T then C else 0 := by
      apply (ih b _).trans
      rw [List.take_append]
      split
      next h =>
        have left : inside S (ps.take (queries l)) := fun p hp => h _ (List.mem_append_left _ hp)
        have right : inside S ((positions l ⟨b.toArray⟩ 6).take ((queries l)-ps.length)) :=
          fun p hp => h _ (List.mem_append_right _ hp)
        have hb : b ∈ T := mem_filter.mpr ⟨mem_univ _,position_mem right⟩
        rw [ite_eq_left (And.intro left hb)]
        simp [C,positions]
      next => exact zero_le
    split
    next yes =>
      apply (supported_sum T _ C (by simpa only [yes,true_and] using step)).trans
      have card := block_card l S r (by unfold r; omega)
      rw [capacity,Nat.cast_mul]
      exact mul_le_mul_left (by exact_mod_cast card : (T.card : ℝ≥0) ≤
        ((S.card*(bucket l))^r * 256^(32-5*r) : Nat)) C
    next no =>
      apply (sum_le_sum (s := univ) (fun b _ => step b)).trans
      simp [no]

def extra (l : Layer) := if l == .last then 1 else 2

def drawFuture (l : Layer) (S : Finset Nat) (d : Digest) : Future :=
  if Wire.ticket d < ticket l then
    more l (inside S) (extra l) d (positions l (firstBytes d) 4)
  else .done false

def massBound (l : Layer) (m : Nat) :=
  (m * bucket l)^4 * ticket l * 256^4 * capacity l m (extra l) 4

theorem draw_mass (l : Layer) (S : Finset Nat) :
    (∑ a : Digest, (drawFuture l S a).risk) * (2^256)^(extra l) ≤
      (massBound l S.card : ℝ≥0) := by
  rw [sum_mul]
  let C : ℝ≥0 := capacity l S.card (extra l) 4
  apply le_trans (b := ((firstBlockAt l (ticket l) S).card : ℝ≥0)*C)
  · apply supported_sum
    intro a
    unfold drawFuture
    split
    next paid =>
      apply (more_mass l S (extra l) a (positions l (firstBytes a) 4)).trans
      split
      next h =>
        have r : min 4 (queries l) = 4 := by cases l <;> decide
        have h₄ := position_mem h
        rw [r] at h₄
        have ha : a ∈ firstBlockAt l (ticket l) S := mem_filter.mpr ⟨mem_univ _,paid,h₄⟩
        rw [ite_eq_left ha]
        simp [positions,C]
      next => exact zero_le
    next => simp [risk]
  · rw [massBound,Nat.cast_mul]
    exact mul_le_mul_left (by exact_mod_cast first_card_at l (ticket l) S :
      ((firstBlockAt l (ticket l) S).card : ℝ≥0) ≤ ((S.card*bucket l)^4*ticket l*256^4 : Nat)) C


/-- The unused bytes of the ticket and continuation digests cancel
exactly. The last continuation contributes 4, 1 and 5 positions. -/
theorem mass_eq (l : Layer) (m : Nat) :
    massBound l m * 2^(64 + 40*queries l) =
      ticket l * (m * bucket l)^queries l * (2^256)^(extra l+1) := by
  cases l <;> norm_num [massBound,capacity,queries,extra] <;> ring

def agreement : Layer → Nat | .first => 69000 | .middle => 6000 | .last => 590

theorem draw_bound (l : Layer) :
    ticket l * ((agreement l + 20) * bucket l)^queries l * 2^139 ≤
      1895 * 2^(64 + 40*queries l) := by cases l <;> decide +kernel

theorem excess (l : Layer) (m H : Nat) (size : m ≤ agreement l + 20 + H) :
    ticket l * (m * bucket l)^queries l * 2^139 * (agreement l + 20)^queries l ≤
      1895 * 2^(64 + 40*queries l) * (agreement l + 20 + H)^queries l := by
  refine le_trans ?_ (Nat.mul_le_mul (draw_bound l) (Nat.pow_le_pow_left size _))
  rw [Nat.mul_pow, Nat.mul_pow]
  exact le_of_eq (by ring)

theorem mass_price (l : Layer) (m H : Nat)
    (size : m ≤ agreement l + 20 + H) :
    let a := agreement l + 20
    massBound l m * 2^139 * a^queries l ≤
      1895 * (2^256)^(extra l+1) * (a+H)^queries l := by
  dsimp only
  have h := excess l m H size
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(64+40*queries l) by positivity)
  have he := mass_eq l m
  generalize agreement l + 20 = a at *
  calc
    _ = massBound l m * 2^(64+40*queries l) * 2^139 * a^queries l := by ring
    _ = ticket l * (m*bucket l)^queries l * 2^139 * a^queries l *
          (2^256)^(extra l+1) := by rw [he]; ring
    _ ≤ _ := (Nat.mul_le_mul_right ((2^256)^(extra l+1)) h).trans (le_of_eq (by ring))
end
end Trial.Entry.Opening.Trace.Draw
