import RadiusBidQuote
import RadiusExperiment

namespace RadiusShorten.Grouped
open RadiusHistory.Deletion
noncomputable section

structure Design where
  R : Rates
  t : ℕ
  gs : List Bid
  c : Limits
  f : ℕ
  rank : ℕ
  emptyLog : ℕ

namespace Design

variable (b : Design)

def used := (b.gs.foldl (add Bid.count Bid.weight) (1,0)).2
def empty := D - b.used

structure Valid : Prop where
  len : 1 < b.t
  k : 0 < b.R.p.k
  mass : b.gs.foldl (add Bid.count Bid.weight) (1,0) = (b.t,b.used)
  small : b.used < D
  cap : valid b.c b.R.p.k b.f b.rank b.gs = true
  field : RadiusLog.Bound U (2^64) (b.R.p.k+b.R.width) b.f
  inverse : RadiusLog.Bound U (Nat.shiftLeft b.R.width 64) (2^64) b.rank
  void : RadiusLog.Bound U (Nat.shiftLeft b.empty 64) D b.emptyLog
  groups : ∀ g ∈ b.gs, Local b.R b.empty g

def group (i : ℕ) := select b.gs (i-1)
def rate (i : ℕ) := (b.group i).price b.R.p.k b.f b.rank (after b.gs (i-1+1))
def suffix (i : ℕ) := money (after b.gs (i-1))

variable {b}

theorem Valid.length (h : b.Valid) : b.t = 1 + size b.gs := by
  have e := final_index b.gs 1 0
  rw [h.mass] at e
  exact e

theorem Valid.index (h : b.Valid) {i : ℕ} (lt : i < b.t) :
    i-1 < size b.gs := by
  have := h.len
  have := h.length
  omega

theorem Valid.row (h : b.Valid) {i : ℕ} (lt : i < b.t) :
    Local b.R b.empty (b.group i) := h.groups _ (select_mem b.gs _ (h.index lt))

theorem Valid.factor (h : b.Valid) : scaledLog b.f ≤ bits b.R.factor := by
  have w := b.R.pos
  have e := scaled_bound (by positivity) (by omega) h.field
  rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add] at e
  exact e

theorem Valid.price (h : b.Valid) (i : ℕ) (lt : i < b.t) (pos : 0 < i) :
    Quote b.R (b.group i).terms (b.rate i) (-biasedLog b.rank) (scaledLog b.f)
      (prob b.empty) (prob (b.group i).weight) (b.suffix i) (b.suffix (i+1)) := by
  unfold suffix
  rw [after_step _ _ (h.index lt),show i+1-1 = i-1+1 by omega]
  exact (h.row lt).quote (Nat.sub_pos_of_lt h.small) h.k h.factor
    (inverse_rank_price b.R.pos h.inverse) _

def protocol (h : b.Valid) : Protocol where
  R := b.R
  t := b.t
  v i := (b.group i).terms
  p := b.rate
  e := prob b.empty
  q i := prob (b.group i).weight
  σ := b.suffix
  P := -biasedLog b.rank
  F := scaledLog b.f
  c := Limits.cap (valid_parts h.cap).1
  upper _ lt _ := (h.row lt).upper
  lower _ lt _ := (h.row lt).lower
  positive := prob_pos (Nat.sub_pos_of_lt h.small)
  mass := normalize Bid.count Bid.weight ⟨0,0,0,0,0,0,0,0⟩ b.gs h.mass h.small
  nonnegative _ lt := (prob_pos (h.row lt).pos).le
  last := by
    unfold suffix
    rw [h.length,Nat.add_sub_cancel_left,after_last,money_zero]
  prices := h.price
  cap _ lt := (endpoints _ (valid_parts h.cap).2 _ (h.index lt)).cover _

theorem base_bound (h : b.Valid) (n : ℕ) :
    n * biasedLog b.emptyLog - (-biasedLog b.rank*b.R.p.k+7) * (b.t-1:ℕ) ≤
      (protocol h).base n := by
  have he := biased_bound (Nat.sub_pos_of_lt h.small) (show 0 < D by decide) h.void
  exact sub_le_sub (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) le_rfl
end Design
end
end RadiusShorten.Grouped
#print axioms RadiusShorten.Grouped.Design.protocol
