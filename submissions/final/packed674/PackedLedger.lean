import PackedCredit
import PackedEligibility

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Whir4Ext Lvm6.Balanced.PackedTable LeanVM.Parameters Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000

-- An outstanding request reserves its mean loss over the next answer.
-- Several requests may be waiting on the same query. Settle them all
-- on that answer, regardless of which transcript prompted the query.
structure Pending where
  query : ByteArray
  loss : Digest → ℝ≥0

def Pending.mean (p : Pending) := (∑ a, p.loss a) / 2^256

def Pending.after (p : Pending) (q : ByteArray) (a : Digest) :=
  if q = p.query then p.loss a else p.mean

def reserve (ps : List Pending) := (ps.map Pending.mean).sum
def settle (ps : List Pending) (q : ByteArray) (a : Digest) :=
  (ps.map fun p => p.after q a).sum

theorem pending_sum (p : Pending) (q : ByteArray) :
    ∑ a, p.after q a = p.mean * 2^256 := by
  by_cases h : q = p.query
  · simp only [Pending.after,h,ite_true,Pending.mean,div_mul_cancel₀ _ (by norm_num : (2 : ℝ≥0)^256 ≠ 0)]
  · simp only [Pending.after,ite_eq_right h,sum_const,card_univ,fintype_card_digest,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm _ p.mean]

theorem settle_sum (ps : List Pending) (q : ByteArray) :
    ∑ a, settle ps q a = reserve ps * 2^256 := by
  induction ps with
  | nil => simp [settle,reserve]
  | cons p ps ih =>
    simp only [settle,reserve,List.map_cons,List.sum_cons,sum_add_distrib,pending_sum,add_mul]
    exact congrArg (p.mean * 2^256 + ·) ih

def pairPending (q : ByteArray) (S : Finset (Digest × Digest)) (a : Digest) : Pending :=
  ⟨q,fun b => if (a,b) ∈ S then 1 else 0⟩

theorem pending_pair (q : ByteArray) (S : Finset (Digest × Digest)) (a : Digest) :
    (pairPending q S a).mean = Wire.credit S a := rfl

-- At most one new charge is issued per fresh query. Previously reserved
-- losses are independent of this limit.
inductive Issued (L : Log) (q : ByteArray) : (Digest → ℝ≥0) → Prop
  | none : Issued L q (fun _ => 0)
  | field (chain : Chain L q) (price : Nat) (bad : Finset E2) (h : bad.card ≤ price) :
      Issued L q (fun a => if a ∈ Wire.charged price bad then 1 else 0)
  | pair (chain : Chain L q) (price : Nat) (bad : Finset (E2 × E2)) (h : bad.card ≤ price*2^128) :
      Issued L q (Wire.credit (Wire.pairCharge price bad))
  | bounded (quiet : Quiet L q) (f : Digest → ℝ≥0) (h : ∑ a, f a ≤ ε4_nn * 2^256) :
      Issued L q f

theorem Issued.bound {L : Log} {q : ByteArray} {f : Digest → ℝ≥0}
    (h : Issued L q f) (cleanL : ¬ FullBad L) :
    ∑ a, f a ≤ (if Quiet L q then ε4_nn else 0) * 2^256 := by
  cases h with
  | none => simp
  | field chain price bad h =>
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter,
      ite_eq_left (quiet_chain cleanL chain)]
    exact Wire.charged_nn price bad h
  | pair chain price bad h =>
    rw [ite_eq_left (quiet_chain cleanL chain)]
    exact Wire.first_charge price bad h
  | bounded quiet f h => rwa [ite_eq_left quiet]

structure Ledger where
  failed : Bool
  pending : List Pending

def Ledger.value (b : Ledger) : ℝ≥0 := if b.failed then 1 else reserve b.pending

structure Accounted (book : Log → Ledger) : Prop where
  initial : (book []).value = 0
  seed : ∀ q a, ¬ FullBad [(q,a)] → (book [(q,a)]).value = 0
  transition : ∀ L q, L ≠ [] → L.length < logCap → ¬ FullBad L →
    (book L).value + risk L < 1 → q ∉ L.map Prod.fst →
    ∃ extra, Issued L q extra ∧ ∀ a, ¬ FullBad (L ++ [(q,a)]) →
      (book (L ++ [(q,a)])).value ≤ settle (book L).pending q a + extra a

theorem Ledger.live {b : Ledger} (h : b.value < 1) : b.failed = false ∧ b.value = reserve b.pending := by
  unfold value at *
  split at h
  · exact False.elim ((lt_irrefl _) h)
  next he => exact ⟨Bool.eq_false_iff.mpr he,ite_eq_right he⟩

attribute [local irreducible] risk
set_option linter.constructorNameAsVariable false in
theorem Accounted.law {book : Log → Ledger} (h : Accounted book) :
    RemainingLaw risk (fun L => (book L).value) where
  empty := h.initial
  first := by
    intro q
    have hz (a : Digest) : clean (fun L => (book L).value) [(q,a)] = 0 := by
      unfold clean
      split
      · rfl
      next he => exact h.seed q a he
    simp only [hz,sum_const_zero,zero_le]
  step := by
    intro L q hn hl hb hs hf
    obtain ⟨extra,hq,step⟩ := h.transition L q hn hl hb hs hf
    apply le_trans (b := ∑ a, (settle (book L).pending q a + extra a))
    · apply sum_le_sum
      intro a _
      unfold clean
      split
      · exact zero_le
      next ha => exact step a ha
    rw [sum_add_distrib,settle_sum,add_mul,(Ledger.live (lt_of_le_of_lt le_self_add hs)).2]
    exact add_le_add le_rfl (hq.bound hb)

end
end Packed674.Machine
