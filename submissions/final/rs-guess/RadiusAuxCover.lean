import RadiusAuxLayout
import RadiusAuxMean
import RadiusAuxLines
import RadiusAuxRounded

namespace RadiusAuxCover
open RadiusCover
noncomputable section

def coord := RadiusHistory.AuxDebit.Floor.x

def classified (P : ℕ → ℕ → ℕ → Prop) (l h i : ℕ) : Prop :=
  ∀ x : ℝ, coord l ≤ x → x ≤ coord h →
    ∃ a b, coord a ≤ x ∧ x ≤ coord b ∧ P a b i

theorem lift_local (P : ℕ → ℕ → ℕ → Prop) (t : Tree) (l h : ℕ)
    (ok : localProofs P t l h) : localProofs (classified P) t l h := by
  have here (l h mask) (a : obligations P l h mask) :
      obligations (classified P) l h mask :=
    fun i hi _ low high => ⟨l,h,low,high,a i hi⟩
  induction t generalizing l h with
  | stop m => exact here l h m ok
  | fork m a b ha hb =>
    rw [localProofs] at ok ⊢
    exact ⟨here _ _ _ ok.1,ha _ _ ok.2.1,hb _ _ ok.2.2⟩

theorem select (P : ℕ → ℕ → ℕ → Prop)
    (ok : localProofs P tree 0 (10^14)) {i : ℕ} (hi : i < 503)
    {x : ℝ} (low : 0 ≤ x) (high : x ≤ 1) :
    ∃ a b, coord a ≤ x ∧ x ≤ coord b ∧ P a b i := by
  have join : ∀ l m h i, l ≤ m → m ≤ h →
      classified P l m i → classified P m h i → classified P l h i := by
    intro l m h i _ _ left right y yl yh
    rcases le_total y (coord m) with le|ge
    · exact left y yl le
    · exact right y ge yh
  apply all_leaves (classified P) join tree (10^14) 503 complete
    (lift_local P tree _ _ ok) i hi x
  · simpa [coord,RadiusHistory.AuxDebit.Floor.x,RadiusHistory.AuxDebit.Floor.M] using low
  · norm_num [coord,RadiusHistory.AuxDebit.Floor.x,RadiusHistory.AuxDebit.Floor.M]
    exact high

open RadiusHistory RadiusHistory.AuxDebit RadiusHistory.AuxDebit.Cell
open Finset
variable {α κ ι : Type} [Fintype α] [Fintype κ]
    (M : Maximum α κ) (v : Dual) (ρ a : ℝ) (c b : ℕ)
    (I : Finset ι) (q : ι → Trial) (δ d : ℝ)

/-- The only information requested from a local check. The debit
ranges must cover inactive sites too. -/
def ValidCell (l u : ℕ) :=
  let L := M.polynomial.law
  ∃ g : ι → Blocks (L.eta/4), ∃ e s : ℝ, ∃ lu : coord l ≤ coord u, ∃ hu : coord u ≤ 1,
    Checked v ρ a c b I (fun i => {q i with r := (g i).late.s}) δ d e s (coord l) (coord u) lu hu ∧
    ∀ i ∈ I, ({q i with r := (g i).late.s} : Trial).Valid c b ∧ (g i).early.c = e ∧
      (g i).early.s = s ∧ (g i).late.c = d ∧ (g i).zero = d ∧
      (g i).early.u ≤ max 0 (hit (c-1) (coord l) - hit (c-2) (coord u)) ∧
      hit (c-1) (coord u) ≤ (g i).early.v ∧
      (b < (q i).t → (g i).late.u ≤ 0 ∧
        hit ((q i).t-2) (coord u) - hit (b-1) (coord l) ≤ (g i).late.v)

/-- All debit and range obligations follow from the common table and
trial metadata. The remaining cell comparison concerns scores only. -/
theorem of_scores (T : Floor.Table (M.polynomial.law.eta/4)) {l u : ℕ}
    (order : l < u) (top : u ≤ Floor.M) (bracket : c < b ∨ I = ∅)
    (hc : c ≤ 32768) (hb : b ≤ 32768)
    (metadata : ∀ i ∈ I, (q i).t ≤ 32768 ∧ ((q i).t = c ∨ b ≤ (q i).t) ∧
      0 ≤ (q i).R ∧ 0 ≤ (q i).V ∧ 0 ≤ (q i).J)
    (scores : Floor.signs I (fun i => {q i with r := (T.later b (q i).t l u).s})
        a δ (T.early c l u).c (T.early c l u).s T.zero c b v ρ l u) :
    ValidCell M v ρ a c b I q δ T.zero l u := by
  have lu : coord l ≤ coord u :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr order.le) Floor.mp.le
  have hu : coord u ≤ 1 := (div_le_one Floor.mp).mpr (by exact_mod_cast top)
  refine ⟨fun i => T.blocks c b (q i).t l u,(T.early c l u).c,(T.early c l u).s,lu,hu,?_,?_⟩
  · apply Floor.signs_checked _ _ _ _ _ _ _ _ _ _ _ order top hc hb
      (T.early c l u).slope bracket _ _ scores lu hu
    · intro i hi
      obtain ⟨ht,side,nn⟩ := metadata i hi
      exact ⟨T.later_valid _ side nn,ht⟩
    · intro eq
      simp [Floor.Table.early,eq,Floor.Table.flat]
  intro i hi
  obtain ⟨ht,side,nn⟩ := metadata i hi
  have E := T.early_range order.le top hc
  exact ⟨T.later_valid _ side nn,rfl,rfl,T.later_intercept _ _ _ _,rfl,
    E.1,E.2,fun _ => T.later_range order.le top hb ht⟩

theorem winner (P : ℕ → ℕ → ℕ → Prop) (ok : localProofs P tree 0 (10^14))
    {idx : ℕ} (hi : idx < 503)
    (cells : ∀ l u, P l u idx → ValidCell M v ρ a c b I q δ d l u)
    (pos : 0 ≤ ρ) (hy : 0 ≤ v.y) (hc : 0 < c)
    (bracket : c < b ∨ I = ∅)
    (size : ρ * Fintype.card κ ≤ M.m)
    (frequency : avg M.p M.polynomial.law.y ≤ a)
    (early : avg M.p (M.polynomial.law.tail c 2) ≤ a)
    (late : a ≤ avg M.p (M.polynomial.law.tail b 2) ∨ (I = ∅ ∧ v.l = 0))
    (hδ : 0 ≤ δ) (cost : M.polynomial.law.eta ≤ δ^2) :
    ∃ i ∈ I, let L := M.polynomial.law
             let t := (q i).t
             0 < (q i).fee + (q i).R * avg M.p (fun j => L.tail t 2 j / L.y j) +
               (q i).V * avg M.p (fun j => tailSum (fun n => L.tail n 2 j) t) +
               (q i).J * ∑ n ∈ range t, reward M a n := by
  let L := M.polynomial.law
  have bounds := frequency_bounds L
  have active (j) (hj : 0 < M.p j) : 0 < L.y j := by
    change 0 < L.y j / (M.m:ℝ) at hj
    exact lt_of_not_ge (fun h => hj.not_ge (div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)))
  have support : avg M.p (fun j => ρ/L.y j) ≤ 1 := by
    have hm : 0 < (M.m:ℝ) := by exact_mod_cast M.hm
    apply le_trans (b := ∑ _j : κ, ρ / M.m)
    · apply sum_le_sum
      intro j _
      rcases (M.ppos j).eq_or_lt with h|h
      · rw [← h,zero_mul]
        exact div_nonneg pos hm.le
      · have hyj := active j h
        change L.y j / M.m * (ρ / L.y j) ≤ ρ / M.m
        exact le_of_eq (by field_simp)
    · simp only [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc]
      rw [div_le_one hm,mul_comm]
      exact size
  have found (j : κ) := select P ok hi (bounds j).1 (bounds j).2
  choose l u low high proof using found
  have witness (j : κ) := cells _ _ (proof j)
  choose g e s lu hu check lines using witness
  obtain ⟨i,mem,good⟩ := crossing v ρ a c b L I q δ d (fun i j => g j i)
    pos hy hc bracket M.pmass M.ppos support frequency early (late.imp_right And.right)
    active (fun j _ => ⟨e j,s j,_,_,lu j,hu j,low j,high j,check j,fun i h =>
      let f := lines j i h
      ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2.1⟩⟩)
  have ne := Finset.nonempty_iff_ne_empty.mp (show I.Nonempty from ⟨i,mem⟩)
  obtain ⟨j,_⟩ : ∃ j, 0 < M.p j := by
    by_contra! h
    have := sum_nonpos (s := univ) (fun j _ => h j)
    linarith [M.pmass]
  have valid := (lines j i mem).1
  have lt := bracket.resolve_right ne
  have side : (q i).t = c ∨ b ≤ (q i).t := valid.1
  have cover (k : κ) : (g k i).Covers (fun n => L.tail n 2 k) c b (q i).t := by
    obtain ⟨left,right,late⟩ := (lines k i mem).2.2.2.2.2
    exact range_from_endpoints L k (g k i) (by omega)
      (by unfold coord Floor.x; positivity) (low k) (high k) (hu k) left right late
  exact ⟨i,mem,transfer a c b q δ M i lt side
    valid.2.2.2.1 early (late.resolve_right (fun h => ne h.1)) hδ cost
    (fun i j => g j i) cover good⟩

end
end RadiusAuxCover
#print axioms RadiusAuxCover.winner
