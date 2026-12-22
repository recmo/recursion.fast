import PackedFutureRun

namespace Packed674.Machine.Future
open RecursionFast Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced.PackedTable Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000

-- Do not stop an individual table's process at one. Some tables may
-- already have failed while their conditional mean is still small.
def totalRisk (xs : List Future) := (xs.map risk).sum

theorem total_live (xs : List Future) (h : totalRisk xs < 1) : (ledger xs).failed = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show totalRisk (x::xs) = x.risk + totalRisk xs from by simp [totalRisk]] at h
    have a : x.risk < 1 := lt_of_le_of_lt le_self_add h
    have b := ih (lt_of_le_of_lt le_add_self h)
    have hx : x.hit = false := by
      cases x with
      | ask => rfl
      | done v => cases v <;> simp_all only [risk,ite_true,lt_self_iff_false,hit]
    change xs.any hit = false at b
    simp [ledger,hx,b]

theorem advance_mean (x : Future) (q : ByteArray) :
    ∑ a : Digest, (advance q a x).risk = x.risk * 2^256 := by
  have constant (v : ℝ≥0) : ∑ _ : Digest, v = v * 2^256 := by
    simp only [sum_const,card_univ,fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm _ v]
  cases x with
  | done b => exact constant _
  | ask k f =>
    by_cases h : q = k
    · simp only [advance,ite_eq_left h,risk,div_mul_cancel₀ _ (by positivity : (2:ℝ≥0)^256 ≠ 0)]
    · simp only [advance,ite_eq_right h]; exact constant _

theorem total_mean (xs : List Future) (q : ByteArray) :
    ∑ a : Digest, totalRisk (xs.map (advance q a)) = totalRisk xs * 2^256 := by
  induction xs with
  | nil => simp [totalRisk]
  | cons x xs ih =>
    simp only [List.map_cons,show ∀ x xs, totalRisk (x::xs) = x.risk + totalRisk xs from fun _ _ => by simp [totalRisk],
      sum_add_distrib,advance_mean,ih,add_mul]

def capital (p : Plan) (L : Log) := totalRisk (track p L)

theorem capital_step (p : Plan) {L : Log} (q : ByteArray) (ne : L ≠ []) (cleanL : ¬FullBad L) :
    ∑ a : Digest, capital p (L ++ [(q,a)]) ≤
      (capital p L + if Quiet L q then ε4_nn else 0) * 2^256 := by
  simp only [capital,track_add,ite_eq_right ne,
    show ∀ x xs, totalRisk (x::xs) = x.risk + totalRisk xs from fun _ _ => by simp [totalRisk],
    sum_add_distrib,total_mean,add_mul]
  rw [add_comm]
  exact add_le_add le_rfl ((p.cost L q).bound cleanL)

-- Plans using a completed domain table may read it as auxiliary input,
-- but never charge a domain reveal or use it to settle a pending test.
def Separate (p : Plan) : Prop :=
  ∀ L q a, q ∈ keys → capital p (L ++ [(q,a)]) ≤ capital p L

end
end Packed674.Machine.Future
