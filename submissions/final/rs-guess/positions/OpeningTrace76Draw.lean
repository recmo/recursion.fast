import OpeningTrace76Mass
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

open Machine.Future (run run_answer run_done)
variable {l : Layer} {pre tail : Log} {q : ByteArray} {a : Digest}

theorem more_run (bad : List Nat → Prop) (n : Nat) (ps : List Nat) {out : List Nat} {last : Digest}
    (clean : ¬FullBad ((pre ++ [(q,a)]) ++ tail))
    (h : (morePositions l n a ps).runLog ((pre ++ [(q,a)]) ++ tail) = some (out,last)) :
    Future.run (more l bad n a ps) tail = .done (decide (bad out)) := by
  induction n generalizing pre tail q a ps with
  | zero =>
    rw [morePositions,OProg.runLog] at h
    cases h
    rw [more,run_done]
  | succ n ih =>
    rw [morePositions] at h
    obtain ⟨b,mem,hb⟩ := Layer.query_inv h
    have later := answer_later clean (b := b) (by rw [ByteArray.append_empty]; exact mem)
    obtain ⟨xs,ys,rfl⟩ := List.append_of_mem later
    have unique : (((pre ++ [(q,a)]) ++ (xs ++ (digestBytes a ++ ByteArray.empty,b)::ys)).map Prod.fst).Nodup :=
      Classical.byContradiction fun e => clean (.inl e)
    rw [List.map_append,List.nodup_append] at unique
    rw [more,ByteArray.append_empty,run_answer _ _ _ _ _ (by simpa only [ByteArray.append_empty] using unique.2.1)]
    rw [← List.append_assoc,show (digestBytes a ++ ByteArray.empty,b)::ys =
      [(digestBytes a ++ ByteArray.empty,b)] ++ ys from rfl,← List.append_assoc] at clean hb
    exact ih _ clean hb

theorem draw_run (S : Finset Nat) {out : List Nat} {last state : Digest} {nonce : ByteArray}
    (clean : ¬FullBad ((pre ++ [(q,a)]) ++ tail))
    (hq : q = digestBytes state ++ nonce)
    (h : (trialDraw l state nonce).runLog ((pre ++ [(q,a)]) ++ tail) = some (some (out,last))) :
    Future.run (drawFuture l S a) tail = .done (decide (inside S out)) := by
  subst q
  unfold trialDraw at h
  split at h
  next =>
    obtain ⟨b,mem,hb⟩ := Layer.query_inv h
    have equal : a = b := by
      have uniq : (((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail).map Prod.fst).Nodup :=
        Classical.byContradiction fun e => clean (.inl e)
      have m : (digestBytes state ++ nonce,a) ∈ (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail := by simp
      obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp m
      obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp mem
      let log := (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail
      have same : (log.map Prod.fst)[i]'(by simpa [log] using hi) =
          (log.map Prod.fst)[j]'(by simpa [log] using hj) := by
        unfold log
        rw [List.getElem_map,List.getElem_map,ei,ej]; rfl
      have ij := uniq.getElem_inj_iff.mp same
      subst j
      rw [ei] at ej
      exact (Prod.mk.inj ej).2
    subst b
    dsimp only at hb
    split at hb
    next paid =>
      obtain ⟨v,hv,ret⟩ := Wire.bind_inv hb
      change some (some v) = some (some (out,last)) at ret
      cases ret
      unfold drawFuture
      rw [ite_eq_left (show Wire.ticket a < ticket l from paid)]
      exact more_run (inside S) _ _ clean hv
    next => cases hb
  next => cases h


def allowance (l : Layer) := agreement l + 20

def multiplier (l : Layer) (H : Nat) : ℝ≥0 :=
  (((allowance l + H : Nat) : ℝ≥0) / allowance l) ^ queries l

theorem draw_price (l : Layer) (H : Nat) (S : Finset Nat) (size : S.card ≤ allowance l + H) :
    ∑ a : Digest, (drawFuture l S a).risk ≤
      Binding.εDraw * multiplier l H * 2^256 := by
  apply le_of_mul_le_mul_right _ (show (0 : ℝ≥0) < (2^256 : ℝ≥0)^(extra l) by positivity)
  refine (draw_mass l S).trans ?_
  have pos : (0 : ℝ≥0) < allowance l := by
    exact_mod_cast (show 0 < allowance l by unfold allowance; omega)
  apply le_of_mul_le_mul_right _ (show (0 : ℝ≥0) < 2^139 * (allowance l : ℝ≥0)^queries l by positivity)
  have h : (massBound l S.card : ℝ≥0) * 2^139 * (allowance l : ℝ≥0)^queries l ≤
      1895 * (2^256)^(extra l+1) * (((allowance l + H : Nat) : ℝ≥0))^queries l := by
    exact_mod_cast mass_price l S.card H size
  rw [← mul_assoc]
  refine h.trans (le_of_eq ?_)
  unfold Binding.εDraw multiplier
  rw [div_pow, inv_pow, pow_succ _ (extra l)]
  field_simp

open Machine.Future (Away digest_away)

theorem more_away (l : Layer) (bad : List Nat → Prop) (n : Nat) (d : Digest) (ps : List Nat) :
    Away (more l bad n d ps) := by
  induction n generalizing d ps with
  | zero => rw [more,Away]; trivial
  | succ n ih =>
    rw [more,Away]
    exact ⟨digest_away d,fun a => ih _ _⟩

def charge (l : Layer) (H : Nat) := Binding.εDraw * (multiplier l H - 1)

theorem cost_split (l : Layer) (H : Nat) :
    Binding.εDraw * multiplier l H = Binding.εDraw + charge l H := by
  have pos : (0 : ℝ≥0) < allowance l := by
    exact_mod_cast (show 0 < allowance l by unfold allowance; omega)
  have ge : 1 ≤ multiplier l H := by
    unfold multiplier
    refine one_le_pow₀ ((one_le_div pos).mpr ?_)
    exact_mod_cast Nat.le_add_right (allowance l) H
  unfold charge
  rw [mul_tsub, mul_one, add_tsub_cancel_of_le (le_mul_of_one_le_right zero_le ge)]

/-- A plan can depend on the previously exposed log. The size proof is
needed at construction so no overlarge set is silently accepted. -/
def drawTest (l : Layer) (H : Nat) (S : Finset Nat) (size : S.card ≤ allowance l + H) :
    Machine.Test where
  run := drawFuture l S
  excess := charge l H
  cost _ _ _ _ := by
    refine (draw_price l H S size).trans ?_
    rw [cost_split]
    refine mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) zero_le
    unfold Binding.εDraw Lvm6.Inner4Ary.Whir4Ext.ε4_nn
    rw [← NNReal.coe_le_coe]; push_cast; norm_num [Lvm6.Inner4Ary.epsIBNum4_120]
  away d := by
    unfold drawFuture
    split
    · exact more_away ..
    · rw [Away]; trivial
end
end Trial.Entry.Opening.Trace.Draw
