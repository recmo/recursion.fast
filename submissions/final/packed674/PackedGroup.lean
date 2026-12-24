import PackedChain
import PackedCopy
import PackedDigest
import LvmFieldE2Correct

namespace Packed674.Wire
open RecursionFast Lvm Lvm.X Lvm.Bip Lvm6.Balanced LeanVM.Parameters Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 350000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

def fieldOf (d : Digest) := (readE ⟨d.toArray⟩ 0).toE2
def ticket (d : Digest) := Layer.little ⟨d.toArray⟩ 16 8

theorem packed_word (d : Digest) (i : Fin 4) :
    LatePoint.lanes d i = (Layer.little ⟨d.toArray⟩ (8*i.val) 8).toUInt64.toBitVec.toFin := by
  let b := ByteArray.mk d.toArray
  have hb : 8*i.val + 8 ≤ b.size := by
    have sz : b.size = 32 := d.size_toArray
    omega
  unfold LatePoint.lanes
  rw [cr_pk_getD',Layer.row_le _ _ hb,DomainLog.le8 _ _ hb]
  rfl

theorem fields_inj {a b : Digest} (h : fieldOf a = fieldOf b) (t : ticket a = ticket b)
    (tail : LatePoint.lanes a 3 = LatePoint.lanes b 3) : a = b := by
  have eq := FE2.toE2_injective h
  apply LatePoint.lanes_injective
  funext i
  fin_cases i
  · rw [packed_word,packed_word]
    exact congrArg (fun w : FE2 => w.re.val.toBitVec.toFin) eq
  · rw [packed_word,packed_word]
    exact congrArg (fun w : FE2 => w.im.val.toBitVec.toFin) eq
  · rw [packed_word,packed_word]
    exact congrArg (fun w : Nat => w.toUInt64.toBitVec.toFin) t
  · exact tail

def charged (price : Nat) (bad : Finset E2) :=
  univ.filter fun d : Digest => ticket d < fee price ∧ fieldOf d ∈ bad

theorem charged_card (price : Nat) (bad : Finset E2) :
    (charged price bad).card ≤ bad.card * fee price * 2^64 := by
  let enc : ↥(charged price bad) → (↥bad × Fin (fee price)) × LatePoint.Coordinate := fun d =>
    ((⟨fieldOf d,(mem_filter.mp d.property).2.2⟩,⟨ticket d,(mem_filter.mp d.property).2.1⟩),
      LatePoint.lanes d 3)
  have he : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    exact fields_inj (congrArg (fun p => p.1.1.val) h)
      (congrArg (fun p => p.1.2.val) h) (congrArg Prod.snd h)
  simpa only [Fintype.card_coe,Fintype.card_prod,LatePoint.Coordinate,Fintype.card_fin] using
    Fintype.card_le_of_injective enc he

theorem charged_budget (price : Nat) (bad : Finset E2) (h : bad.card ≤ price) :
    (charged price bad).card * 2^139 ≤ 1895 * 2^256 := by
  have hf : price * fee price ≤ 1895 * 2^53 := Nat.mul_div_le _ _
  have small := (Nat.mul_le_mul_right (fee price) h).trans hf
  exact (Nat.mul_le_mul_right _ ((charged_card price bad).trans
    (Nat.mul_le_mul_right _ small))).trans (by decide)

theorem group_success {L : Log} {c t : Cursor} {x : FE2} {price : Nat}
    (h : Success L (group price) c x t) :
    ∃ b u d, Success L (takeBytes 8) c b u ∧ Success L advance u d t ∧
      ticket d < fee price ∧ fieldOf d = x.toE2 := by
  unfold group at h
  obtain ⟨b,u,hb,h⟩ := success_bind h
  obtain ⟨d,v,hd,h⟩ := success_bind h
  obtain ⟨a,w,hg,h⟩ := success_bind h
  by_cases ok : ticket d < fee price
  · unfold ticket at ok
    simp only [guard,ok,ite_true] at hg
    change some (some PUnit.unit,v) = some (some a,w) at hg
    cases hg
    change some (some (readE ⟨d.toArray⟩ 0),v) = some (some x,t) at h
    cases h
    exact ⟨b,u,d,hb,hd,ok,rfl⟩
  · unfold ticket at ok
    simp only [guard,ite_eq_right ok] at hg
    change some (none,v) = some (some a,w) at hg
    cases hg


open scoped NNReal
open Packed674.Machine Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext

theorem charged_nn (price : Nat) (bad : Finset E2) (h : bad.card ≤ price) :
    ((charged price bad).card : ℝ≥0) ≤ ε4_nn * 2^256 := by
  have aux (n : Nat) (hn : n * 2^139 ≤ 1895 * 2^256) : (n : ℝ≥0) ≤ ε4_nn * 2^256 := by
    have hu : (n : ℝ) * 2^139 ≤ 1895 * 2^256 := by exact_mod_cast hn
    rw [← NNReal.coe_le_coe]
    unfold ε4_nn
    push_cast
    norm_num [epsIBNum4_120]
    linarith
  exact aux _ (charged_budget price bad h)

-- One query can increase the clean potential by at most one on a
-- charged answer. Every other answer has nonpositive drift.
theorem group_drift (f : Log → ℝ≥0) (L : Log) (q : ByteArray) (hq : Quiet L q)
    (price : Nat) (bad : Finset E2) (h : bad.card ≤ price)
    (bound : ∀ a, clean f (L ++ [(q,a)]) ≤ f L + 1)
    (rise : ∀ a, f L < clean f (L ++ [(q,a)]) → ticket a < fee price ∧ fieldOf a ∈ bad) :
    ∑ a : Digest, clean f (L ++ [(q,a)]) ≤
      (f L + if Quiet L q then ε4_nn else 0) * 2^256 := by
  apply le_trans (b := ∑ a : Digest, (f L + if a ∈ charged price bad then 1 else 0))
  · refine sum_le_sum fun a _ => ?_
    split
    · exact bound a
    next ha =>
      rw [add_zero]
      exact le_of_not_gt fun e => ha (mem_filter.mpr ⟨mem_univ _,rise _ e⟩)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,fintype_card_digest,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter,ite_eq_left hq,add_mul,
    Nat.cast_pow,Nat.cast_ofNat,mul_comm _ (f L)]
  exact add_le_add le_rfl (charged_nn price bad h)

end
end Packed674.Wire
