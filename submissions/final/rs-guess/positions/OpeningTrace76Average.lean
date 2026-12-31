import OpeningTrace76Mask
namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced Lvm6.Balanced.Table Finset Opening76Bank Opening76Ledger
open Machine (Future Quiet Test Dispatch schedule selectTest chooseTest tree merkle_plan)
open Machine.Future (Plan capital advance track track_add risk totalRisk)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys maskLimit
def Separate (p : Plan) : Prop :=
  ∀ L q a, q ∈ keys → capital p (L ++ [(q,a)]) ≤ capital p L

def Away : Future → Prop
  | .done _ => True
  | .ask q f => q ∉ keys ∧ ∀ a, Away (f a)

theorem key_length {q : ByteArray} (hq : q ∈ keys) : q.size = 16 := by
  unfold keys at hq
  obtain ⟨l,_,hl⟩ := mem_biUnion.mp hq
  obtain ⟨g,_,rfl⟩ := mem_image.mp hl
  exact DomainLog.length_request _ _

theorem digest_away (d : Digest) : digestBytes d ∉ keys := by
  intro h
  have e := key_length h
  rw [show (digestBytes d).size = 32 from d.size_toArray] at e
  exact (by decide : (32:Nat) ≠ 16) e

theorem advance_away (q : ByteArray) (a : Digest) {x : Future} (h : Away x) :
    Away (advance q a x) := by
  cases x with
  | done => exact h
  | ask k f =>
    rw [advance]
    split
    · rw [Away] at h; exact h.2 a
    · exact h

theorem track_away (p : Plan) (ok : ∀ L q a, Away (p.issue L q a)) (L : Log) :
    ∀ x ∈ track p L, Away x := by
  induction L using List.reverseRecOn with
  | nil => simp [track,List.reverseRecOn]
  | append_singleton L e ih =>
    obtain ⟨q,a⟩ := e
    rw [track_add]
    split
    · simp
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hm
    · exact ok ..
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    exact advance_away _ _ (ih _ hy)

theorem separate_of_away (p : Plan) (ok : ∀ L q a, Away (p.issue L q a))
    (skip : ∀ L q a, q ∈ keys → p.issue L q a = .done false) : Separate p := by
  intro L q a hq
  have stay : (track p L).map (advance q a) = track p L := by
    refine (List.map_congr_left (f := advance q a) (g := id) (l := track p L) ?_).trans (List.map_id _)
    intro x hx
    have away := track_away p ok L x hx
    cases x with
    | done => rfl
    | ask k f =>
      rw [Away] at away
      rw [advance,ite_eq_right (show q ≠ k from fun e => away.1 (e ▸ hq))]
      rfl
  unfold capital
  rw [track_add]
  split
  · simp [totalRisk]
  · simp [stay,skip _ _ _ hq,totalRisk,risk]

abbrev Plans := ∀ u : Assignment keys, Fin (maskLimit u) → Future.Plan

namespace Plans

def funds (p : Plans) (u : Assignment keys) (L : Log) : ℝ≥0 :=
  ∑ i, Future.capital (p u i) L

def value (p : Plans) (L : Log) : ℝ≥0 :=
  (∑ u : Assignment keys, funds p (complete L u) L) / Fintype.card (Assignment keys)

theorem funds_live (p : Plans) (u : Assignment keys) (L : Log) (h : funds p u L < 1)
    (i : Fin (maskLimit u)) : (Future.book (p u i) L).failed = false := by
  apply Future.total_live
  exact lt_of_le_of_lt (single_le_sum (f := fun i => Future.capital (p u i) L)
    (fun _ _ => zero_le) (mem_univ i)) h

theorem funds_step_with (p : Plans) (u : Assignment keys) {L : Log} {q : ByteArray}
    {E : ℝ≥0} (hE : ∑ i, (p u i).excess L q ≤ E)
    (ne : L ≠ []) (cleanL : ¬FullBad L) :
    ∑ d : Digest, funds p u (L ++ [(q,d)]) ≤
      (funds p u L + if Quiet L q then (maskLimit u : ℝ≥0) * ε4_nn + E else 0) * 2^256 := by
  unfold funds
  rw [sum_comm]
  apply (sum_le_sum (fun i _ => Future.capital_step (p u i) q ne cleanL)).trans
  rw [← sum_mul,sum_add_distrib]
  refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) zero_le
  by_cases hq : Quiet L q
  · simp only [ite_eq_left hq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact add_le_add le_rfl hE
  · simp [ite_eq_right hq]

theorem reveal (p : Plans) (sep : ∀ u i, Separate (p u i)) (L : Log) (q : ByteArray)
    (fresh : q ∉ L.map Prod.fst) (hq : q ∈ keys) :
    ∑ d : Digest, value p (L ++ [(q,d)]) ≤ value p L * 2^256 := by
  have none : answer L q = none := by
    apply List.find?_eq_none.mpr
    intro e he hm
    exact fresh (List.mem_map.mpr ⟨e,he,of_decide_eq_true hm⟩)
  let f := fun u : Assignment keys => funds p (complete L u) L
  have swap : (∑ d : Digest, ∑ u, f (Function.update u ⟨q,hq⟩ d)) =
      (∑ u, f u) * 2^256 := by
    rw [← swap_average ⟨q,hq⟩ f,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
  unfold value
  rw [← sum_div,div_mul_eq_mul_div,← swap]
  refine div_le_div_of_nonneg_right ?_ zero_le
  refine sum_le_sum fun d _ => sum_le_sum fun u _ => ?_
  rw [show complete (L ++ [(q,d)]) u = complete L (Function.update u ⟨q,hq⟩ d) from
    complete_fresh L u ⟨q,hq⟩ d none]
  exact sum_le_sum fun i _ => sep _ i L q d hq

theorem outside_with (p : Plans) {L : Log} {q : ByteArray} {E : ℝ≥0}
    (hE : ∀ u, ∑ i, (p u i).excess L q ≤ E) (ne : L ≠ [])
    (valid : ¬FullBad L) (hq : q ∉ keys) :
    ∑ d : Digest, value p (L ++ [(q,d)]) ≤
      (value p L + if Quiet L q then maskRate L + E else 0) * 2^256 := by
  let N := Fintype.card (Assignment keys)
  have hn : (N : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold value
  simp only [complete_other L _ _ hq]
  rw [← sum_div,sum_comm]
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum (fun u _ =>
    funds_step_with p (complete L u) (q := q) (hE _) ne valid)) zero_le)
  rw [← sum_mul,sum_add_distrib,mul_div_right_comm,add_div]
  by_cases h : Quiet L q
  · have hn' : ((Fintype.card (Assignment keys) : ℕ) : ℝ≥0) ≠ 0 := hn
    simp only [ite_eq_left h, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      add_div, mul_div_cancel_left₀ _ hn', maskRate, le_refl]
  · simp only [ite_eq_right h,sum_const_zero,zero_div,le_refl]

end Plans
theorem Plans.zero (p : Plans) (L : Log) (short : L.length ≤ 1) : Plans.value p L = 0 := by
  have empty (b : Future.Plan) : Future.track b L = [] := by
    cases L with
    | nil => simp [Future.track,List.reverseRecOn]
    | cons hd tl =>
      cases tl with
      | nil => simpa using Future.track_add b [] hd.1 hd.2
      | cons => simp at short
  unfold Plans.value
  rw [sum_eq_zero,zero_div]
  intro u _
  unfold Plans.funds
  exact sum_eq_zero fun i _ => by simp only [Future.capital,empty,Future.totalRisk,List.map_nil,List.sum_nil]

def primary (u : Assignment keys) : Fin (maskLimit u) :=
  ⟨0,mask_pos u⟩

end
end Packed674.Opening76Domain
