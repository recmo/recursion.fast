import OpeningTrace76Prices

-- Generalize the release chart agreement and candidate selection proofs
-- to the public array lengths and both probe counts.
namespace Trial.Entry.Opening.Trace.Domain
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Machine BEEP ProbePath Packed674.Layer Recovery
open Machine.Charts (coords domain chooseRow exists_row)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000

variable {n : Nat} (x : Fin n → Word)

def representative (R : Finset (Fin n)) (i : Fin (univ.image x).card) :=
  chooseRow x R ((coords x).symm i)

theorem index_rep (R : Finset (Fin n)) (i : Fin (univ.image x).card) :
    index x (representative x R i) = i := by
  apply (coords x).symm.injective
  rw [index,Equiv.symm_apply_apply]
  apply Subtype.ext
  change x (chooseRow x R _) = _
  unfold chooseRow
  split
  next h => exact h.choose_spec.2
  next => exact (mem_filter.mp (min'_mem _ (exists_row x ((coords x).symm i)))).2

theorem retained (hr : ¬ Repeats 16 x) (R S : Finset (Fin n)) :
    S.card ≤ (univ.filter fun i => representative x R i ∈ S).card + 15 := by
  let f := representative x R
  let hit := univ.filter fun i => f i ∈ S
  have large := agreement_allowance x hr univ
  have small : (univ \ redundant x).card ≤ (univ.image x).card := by
    rw [← card_image_of_injOn (f := x) (s := univ \ redundant x)
      (fun i hi j hj => representative_inj x (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2)]
    exact card_le_card (image_mono x (subset_univ _))
  have inj : Function.Injective f := Function.LeftInverse.injective (index_rep x R)
  have miss : (univ \ hit).image f ⊆ univ \ S := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_sdiff.mpr ⟨mem_univ _,fun h =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  have b := card_le_card miss
  rw [card_image_of_injective _ inj,card_sdiff_of_subset (subset_univ _),
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at b
  have c := card_le_univ S
  rw [← card_univ] at c
  change S.card ≤ hit.card + 15
  omega

theorem folded_agreement {marks : Nat} (hr : ¬ Repeats 16 x) (R S : Finset (Fin n))
    (large : marks + 21 ≤ S.card) (data : Fin n → ByteArray)
    (cs : Array (FE2 × FE2)) (count : cs.size = 4) (P : E2[X])
    (hit : ∀ j ∈ S, RowFold.result (x j) cs (data j) = P.eval (embed (x j))) :
    marks + 6 ≤ (agree (domain x) (fun _ => P)
      (foldsQ (domain x) (m := 0) 4 (cs.toList.map roundOf) (lanesWord (Charts.rows x data R)))).card := by
  have h := retained x hr R S
  refine le_trans (b := (univ.filter fun i => representative x R i ∈ S).card)
    (by omega) (card_le_card ?_)
  intro i hi
  have e := (at_index x (representative x R i)).symm
  rw [index_rep] at e
  apply (mem_agree _ _ _ _).mpr
  intro b
  rw [lane0_eq b,← packed_fold _ _ _ (RowFold.pointK (x (representative x R i))) e.symm cs count]
  rw [← e]
  exact (hit _ (mem_filter.mp hi).2).symm


variable (data : Fin n → ByteArray)

def Candidate (marks : Nat) (W : BEEP.Weight) (claim : E2)
    (cs : List Packed674.Sample) (T : Tup E2 4) : Prop :=
  W T = claim ∧ Adaptive.passes cs T ∧ ∃ R ∈ Charts.choices x,
    marks + 2 ≤ (agree (domain x) T (lanesWord (Charts.rows x data R))).card

def initial (marks : Nat) (W : BEEP.Weight) (claim : E2) (cs : List Packed674.Sample)
    (R : Finset (Fin n)) : BEEP.State (univ.image x).card 4 :=
  ⟨lanesWord (Charts.rows x data R),W,claim,fun T => ¬Candidate x data marks W claim cs T⟩

theorem initial_safe (d marks : Nat) (W : BEEP.Weight) (claim : E2)
    (cs : List Packed674.Sample) (R : Finset (Fin n)) (h : R ∈ Charts.choices x) :
    BEEP.safe (domain x) d (marks + 2) (initial x data marks W claim cs R) cs := by
  intro T _ enough bad eq
  exact bad.1 ⟨eq,bad.2,R,h,enough⟩

def select (d marks : Nat) (cs : List Packed674.Sample) : Tup E2 4 :=
  if h : ∃ T ∈ candidates x d marks data, passes cs T then h.choose else 0

variable {d marks k : Nat} {cs : List Packed674.Sample} {W : BEEP.Weight} {claim : E2}

theorem select_eq {T : Tup E2 4} (deg : DegLE d T) (cand : Candidate x data marks W claim cs T)
    {v : ProbeVector 4 k} (read : ∀ i, fullRead cs (v i))
    (safe : v ∉ clash k (candidates x d marks data)) : select x data d marks cs = T := by
  obtain ⟨_,checks,R,hR,large⟩ := cand
  have mem : T ∈ candidates x d marks data := mem_biUnion.mpr ⟨R,hR,(mem_tupleList _ _ _ _ _).mpr
    ⟨deg,(Nat.le_add_right _ _).trans large⟩⟩
  have ex : ∃ U ∈ candidates x d marks data, passes cs U := ⟨T,mem,checks⟩
  rw [select,dite_eq_left ex]
  apply unique safe ex.choose_spec.1 mem
  intro i
  obtain ⟨check,hread,eq⟩ := read i
  rw [eq]
  exact (ex.choose_spec.2 check hread).trans (checks check hread).symm

def floor (marks i : Nat) := marks + 3 + i

def Matches (S : Finset (Fin n)) (T : Tup E2 4) :=
  ∀ {m : Nat} (pos : Fin m → Fin n) (dom : Fin m ↪ K),
    (∀ i, pos i ∈ S) → (∀ i, dom i = wK (x (pos i))) →
    (univ \ agree (extension dom) (lanesPoly T) (values fun i => data (pos i))).card ≤ 4

theorem recover_rows {S : Finset (Fin n)} {a : Pairs} {P : E2[X]}
    (hr : ¬ Repeats 16 x) (large : marks + 21 ≤ S.card)
    (count : a.size = 4) (hd : P.natDegree ≤ d)
    (hit : ∀ j ∈ S, RowFold.result (x j) a (data j) = P.eval (embed (x j)))
    {v : ProbeVector 4 k} (read : ∀ i, fullRead cs (v i))
    (clear : v ∉ clash k (candidates x d marks data))
    (good : ∀ R ∈ Charts.choices x, marks + 6 ≤ (agree (domain x) (fun _ => P)
      (foldsQ (domain x) (m := 0) 4 (a.toList.map roundOf) (lanesWord (Charts.rows x data R)))).card →
      ¬ pulls (domain x) (m := 0) (floor marks) d 0 4
        (a.toList.map roundOf) (lanesWord (Charts.rows x data R))
        (fun T => ¬Candidate x data marks W claim cs T) (fun _ => P)) :
    let T := select x data d marks cs
    DegLE d T ∧ Candidate x data marks W claim cs T ∧ Matches x data S T := by
  have deg : DegLE d (fun _ : Fin 0 → Bool => P) := fun _ => hd
  have noPull R hR := good R hR (folded_agreement x hr R _ large data a count P hit)
  let B := fun T => ¬Candidate x data marks W claim cs T
  have lift := four_lift (domain x) (Charts.rows x data ∅) d B (floor marks) a
  obtain ⟨T,ht,_,hb⟩ := lift (fun _ => P) ∅ 0 deg (by simp) (noPull ∅ (by simp [Charts.choices]))
  have cand := not_not.mp hb
  have eq := select_eq x data ht cand read clear
  dsimp only
  refine ⟨eq.symm ▸ ht,eq.symm ▸ cand,?_⟩
  intro m pos dom hp hx
  have inj : Function.Injective (fun j => x (pos j)) := by
    intro i j e
    exact dom.injective ((hx i).trans ((congrArg wK e).trans (hx j).symm))
  obtain ⟨R,hR,chosen⟩ := Charts.selected x data pos inj
  let D := domain x
  let raw := Charts.rows x data R
  obtain ⟨Q,hq,hb,err⟩ := restrict_four D raw dom (fun j => data (pos j))
    B (floor marks) a (fun _ => P) deg (noPull R hR) (fun j => by
      obtain ⟨i,hi,he⟩ := chosen j
      refine ⟨i,hi.trans (congrArg (algebraMap K E2) (hx j).symm),he,?_⟩
      change D i = _ at hi
      change raw i = _ at he
      apply (mem_agree _ _ _ _).mpr
      intro b
      rw [lane0_eq b,← packed_fold D raw i (RowFold.pointK (x (pos j))) hi a count,he,hi]
      exact (hit _ (hp j)).symm)
  rw [select_eq x data hq (not_not.mp hb) read clear]
  exact err

end
end Trial.Entry.Opening.Trace.Domain
