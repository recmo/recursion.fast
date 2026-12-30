import RadiusL2Trial
import RadiusIncome

namespace RadiusL2
open Finset RadiusShorten
open scoped Classical
noncomputable section

def Cover {τ : Type} [Fintype τ] (T : τ → Trial) :=
  ∀ (cap N z : ℝ), ((cap = 2 ∧ N = 159503725) ∨ (cap = 0 ∧ N = 2552059616)) →
    z ∈ Set.Ioc (0:ℝ) 1 →
    ∃ (B : Band) (U : Finset τ),
      (B.fee = 0 ∨ (B.cap = cap ∧ cap = 2)) ∧ B.l ≤ z ∧ z ≤ B.h ∧
      B.valid (blend U (fun t => (T t).payoff)) ∧ ∀ t ∈ U, (T t).N ≤ N ∧ (T t).active z

variable {ι F V : Type} [Fintype ι] [Field F] [AddCommGroup V] [Module F V]

variable (V) in
def Run (T : Trial) (x : ι → F) : Prop :=
  ∃ (α : Type) (s : α → Finset ι) (f : α → Fin 101 → V) (P : Selection s target),
    Agrees x s f ∧ (∀ a, (s a).card = 590) ∧ T.N ≤ P.A.card ∧
    T.active P.θ ∧ ¬ T.bounded P

theorem main_bound {τ α : Type} [Fintype τ] [Fintype α] {T : τ → Trial}
    (cover : Cover T) (n : Fintype.card ι = 2752512)
    {x : ι → F} (safe : ∀ t, ¬ Run V (T t) x)
    {s : α → Finset ι} {f : α → Fin 101 → V}
    (ok : Agrees x s f) (size : ∀ a, (s a).card = 590) :
    Fintype.card α ≤ 2^76 := by
  by_contra! h
  have ne : Nonempty α := Fintype.card_pos_iff.mp ((by norm_num : 0 < 2^76).trans h)
  obtain ⟨P⟩ := select ne target_pos (by norm_num [target] : target ≤ (590:ℕ)) size
  have both (a b : α) (hab : a ≠ b) : (s a ∩ s b).card ≤ 101 :=
    (ok.overlap a b hab.symm).le
  obtain ⟨t,_,card,act,win⟩ := P.region n h size (T:=univ) (score:=fun t => (T t).payoff)
    (fun t => (T t).N) (fun t => (T t).active) (by
      intro cap N z hc hz
      obtain ⟨B,U,hU⟩ := cover cap N z hc hz
      exact ⟨B,U,subset_univ _,hU⟩)
  exact safe t ⟨α,s,f,P,ok,size,card,act,fun bound =>
    win.not_ge ((T t).nonpositive P n size both card act bound)⟩

def matching (x : ι → F) (D : Finset ι) (table : ι → V) (f : Fin 101 → V) :=
  D.filter fun j => vectorEval f (x j) = table j

def candidates (pool : Finset (Fin 101 → V)) (x : ι → F) (D : Finset ι) (table : ι → V) :=
  pool.filter fun f => 590 ≤ (matching x D table f).card

theorem list_size {τ : Type} [Fintype τ] {T : τ → Trial}
    (cover : Cover T) (n : Fintype.card ι = 2752512)
    {x : ι → F} (safe : ∀ t, ¬ Run V (T t) x)
    (pool : Finset (Fin 101 → V)) (D : Finset ι) (distinct : Set.InjOn x (D : Set ι))
    (table : ι → V) : (candidates pool x D table).card ≤ 2^76 := by
  let L := candidates pool x D table
  have enough (u : L) : 590 ≤ (matching x D table u.val).card := (mem_filter.mp u.property).2
  choose s sub size using fun u : L => exists_subset_card_eq (enough u)
  have mark (u : L) (j : ι) (hj : j ∈ s u) := mem_filter.mp (sub u hj)
  have good : Agrees x s (fun u : L => u.val) := by
    refine ⟨Subtype.val_injective,distinct.mono ?_,?_⟩
    · rintro j ⟨u,hj⟩
      exact (mark u j hj).1
    · intro a u j ha hu
      exact (mark a j ha).2.trans (mark u j hu).2.symm
  have h := main_bound cover n safe good size
  rwa [Fintype.card_coe] at h

end
end RadiusL2
#print axioms RadiusL2.list_size
