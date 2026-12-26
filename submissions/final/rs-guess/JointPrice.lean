import TrialReader
import PackedBundle0341
import ShortLayer0
import ShortLayer1
import ShortLayer2

/- Joint initial-domain bound for the shortened 15/12/9 candidate.
The three word functions are sampled uniformly. All marks and sublists
inside each Bad predicate may be chosen after observing the function. -/
namespace Packed674.Columns14.JointPrice
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced Finset
open Adaptive.DensePruning
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
attribute [local instance] Columns14Bound.wordFintype
attribute [local irreducible] Finset.univ Fintype.card Finset.card

private theorem repeats (n w : Nat) (hw : n^16 * n^16 ≤ w * 2^760) :
    (univ.filter (Repeats 16 : (Fin n → Word) → Prop)).card * 2^264 ≤
      w * Fintype.card (Fin n → Word) := by
  have hs : Fintype.card Word = 2^64 :=
    (Fintype.card_congr Columns14Bound.wordEquiv).trans (Fintype.card_fin _)
  rw [← Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_right _ (show (0:Nat) < 2^760 by positivity)
  rw [Nat.mul_assoc, show (2:Nat)^264 * 2^760 = Fintype.card Word ^ 16 by rw [hs]; decide]
  refine (repeat_count n 16 Word).trans ?_
  rw [Nat.mul_right_comm w]
  exact Nat.mul_le_mul_right _ hw

def exceptional {n : Nat} (bad : (Fin n → Word) → Prop) [DecidablePred bad] :=
  univ.filter bad ∪ univ.filter (Repeats 16 : (Fin n → Word) → Prop)

private theorem add {n a b : Nat} (P : (Fin n → Word) → Prop) [DecidablePred P]
    (h : (univ.filter P).card * 2^264 ≤ a * Fintype.card (Fin n → Word))
    (hw : n^16 * n^16 ≤ b * 2^760) :
    (exceptional P).card * 2^264 ≤ (a+b) * Fintype.card (Fin n → Word) := by
  unfold exceptional
  refine (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add h (repeats n b hw)

local notation "A" => (Fin 15204352 → Word)
local notation "B" => (Fin 3801088 → Word)
local notation "C" => (Fin 2752512 → Word)

def badProduct {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (x : Finset X) (y : Finset Y) (z : Finset Z) :=
  (x ×ˢ (univ ×ˢ univ)) ∪ (univ ×ˢ (y ×ˢ univ)) ∪ (univ ×ˢ (univ ×ˢ z))

local notation "excluded" => (badProduct
  (exceptional (ShortLayer0Bound.Bad 77 112000))
  (exceptional (ShortLayer1Bound.Bad 77 8100))
  (exceptional (ShortLayer2Bound.Bad 76 750)))

private theorem union_bound {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (x : Finset X) (y : Finset Y) (z : Finset Z) {a b c : Nat}
    (hx : x.card * 2^264 ≤ a * Fintype.card X)
    (hy : y.card * 2^264 ≤ b * Fintype.card Y)
    (hz : z.card * 2^264 ≤ c * Fintype.card Z) :
    (badProduct x y z).card * 2^264 ≤ (a+b+c) * Fintype.card (X × Y × Z) := by
  unfold badProduct
  refine (Nat.mul_le_mul_right _ ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))).trans ?_
  simp only [card_product,card_univ,Fintype.card_prod,Nat.add_mul]
  have h0 := Nat.mul_le_mul_right (Fintype.card Y * Fintype.card Z) hx
  have h1 := Nat.mul_le_mul_right (Fintype.card X * Fintype.card Z) hy
  have h2 := Nat.mul_le_mul_right (Fintype.card X * Fintype.card Y) hz
  convert Nat.add_le_add (Nat.add_le_add h0 h1) h2 using 1 <;> ring

/-- 111 band charges and 13 charges for sixteen or more duplicate points.
The larger first domain does not meet the old 2^23 repeat lemma. -/
theorem joint : (excluded).card * 2^264 ≤ (37+11+(43+1)+(31+1)) * Fintype.card (A × B × C) :=
  union_bound (X := A) (Y := B) (Z := C) (a := 37+11) (b := 43+1) (c := 31+1)
    (exceptional (ShortLayer0Bound.Bad 77 112000))
    (exceptional (ShortLayer1Bound.Bad 77 8100))
    (exceptional (ShortLayer2Bound.Bad 76 750))
    (add (n := 15204352) (a := 37) (b := 11) (ShortLayer0Bound.Bad 77 112000)
      ShortLayer0Bound.list_bound_exact (by decide))
    (add (n := 3801088) (a := 43) (b := 1) (ShortLayer1Bound.Bad 77 8100)
      ShortLayer1Bound.list_bound_exact (by decide))
    (add (n := 2752512) (a := 31) (b := 1) (ShortLayer2Bound.Bad 76 750)
      ShortLayer2Bound.list_bound_exact (by decide))

end
end Packed674.Columns14.JointPrice
#print axioms Packed674.Columns14.JointPrice.joint

namespace Packed674.Columns14.JointPrice
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Packed674.Machine ProbePath
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2048

def degree : Fin 3 → Nat := ![24837,1555,100]
def bits : Fin 3 → Nat := ![77,77,76]
def seed : Fin 3 → Nat := ![47485,1144,20]
def cuts : Fin 3 → Fin 4 → Nat
  | 0 => ![77761,66127,56233,47818]
  | 1 => ![1188,1282,1384,1493]
  | 2 => ![11,17,26,38]

def probes (k : Fin 3) : ProbePath 3 6 :=
  .step 1 (cuts k 0) (seed k)
    (.step 1 (cuts k 1) (seed k)
      (.step 1 (cuts k 2) (seed k) (.last (cuts k 3))))

theorem valid_probes (k : Fin 3) : ProbePath.valid (probes k) := by
  fin_cases k <;> simp [probes,ProbePath.valid,cuts,seed]

/-- Seed reserve, with the same conflict allowance as the full-length verifier. -/
theorem spare (k : Fin 3) :
    mass (degree k) (2^bits k) (probes k) + 1 / 2^256 ≤ ProbePath.reserve (seed k) := by
  fin_cases k <;>
    norm_num [mass,probes,cuts,seed,degree,bits,
      seedRate,tripleCount,tripleFloor,ProbePath.reserve,ProbePath.cutoff,card_E2] <;>
    rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> norm_num

def points : Fin 3 → Nat := ![15204352,3801088,2752512]
def agree : Fin 3 → Nat := ![112000,8100,750]
def draws : Fin 3 → Nat := ![15,12,9]
def ticket : Fin 3 → Nat := ![4902385640642,5553547296460,4780808441939]
def preimages (k : Fin 3) := (2^40 + points k - 1) / points k
def width (k : Fin 3) (r : Nat) :=
  if k = 0 ∧ r < 3 then 29 else if r < ![6,3,2] k then 30 else 31

theorem draw_bound (k : Fin 3) :
    ticket k * ((agree k + 20) * preimages k)^draws k * 2^139 ≤
      1895 * 2^(64 + 40*draws k) := by fin_cases k <;> decide

theorem excess (k : Fin 3) (m H : Nat) (size : m ≤ agree k + 20 + H) :
    ticket k * (m * preimages k)^draws k * 2^139 * (agree k + 20)^draws k ≤
      1895 * 2^(64 + 40*draws k) * (agree k + 20 + H)^draws k := by
  refine le_trans ?_ (Nat.mul_le_mul (draw_bound k) (Nat.pow_le_pow_left size _))
  rw [Nat.mul_pow, Nat.mul_pow]
  exact le_of_eq (by ring)

theorem short_labels (k : Fin 3) (r : Nat) (short : width k r < 31) :
    1895 * 2^238 * ((agree k + 20 + 2^r)^draws k - (agree k + 20)^draws k) ≤
      1841 * 2^(8 * width k r) * (agree k + 20)^draws k := by
  have h : r < 6 := by
    by_contra! h
    have h3 : ¬r < 3 := by omega
    have h2 : ¬r < 2 := by omega
    fin_cases k <;> simp [width,h3,h2,not_lt.mpr h] at short
  fin_cases k <;> interval_cases r <;> decide

theorem ticket_reserve (k : Fin 3) :
    33 * 2^51 * ticket k + 4440 ≤ 54 * 2^93 := by fin_cases k <;> decide

/-- Relate the executable layer selector to the indexing used in the bounds. -/
def index : Layer → Fin 3 | .first => 0 | .middle => 1 | .last => 2

theorem reader_prices (l : Layer) :
    Trial.sites l = points (index l) ∧ Trial.queries l = draws (index l) ∧
    Trial.ticket l = ticket (index l) ∧ Trial.seedPrice l = seed (index l) ∧
    Trial.trialPrices l = Array.ofFn (fun j : Fin 4 =>
      cuts (index l) j + 2 + if j.val < 3 then seed (index l) else 0) := by
  cases l <;> decide

theorem reader_width (l : Layer) (id : Nat) :
    Trial.width l id = if id.log2 = 0 then 32 else
      width (index l) (Trial.depth l - id.log2) := by
  by_cases root : id.log2 = 0
  · simp [Trial.width,root]
  generalize h : Trial.depth l - id.log2 = r
  unfold Trial.width
  simp only [h,root,↓reduceIte]
  by_cases a : r < 3 <;> by_cases b : r < 6 <;> by_cases c : r < 2 <;>
    cases l <;> simp [index,width,a,b,c]

theorem reader_draw_bound (l : Layer) :
    Trial.ticket l * ((agree (index l) + 20) *
      ((2^40 + Trial.sites l - 1) / Trial.sites l))^Trial.queries l * 2^139 ≤
      1895 * 2^(64 + 40*Trial.queries l) := by
  obtain ⟨n,q,t,_⟩ := reader_prices l
  rw [n,q,t]
  exact draw_bound (index l)

end
end Packed674.Columns14.JointPrice
