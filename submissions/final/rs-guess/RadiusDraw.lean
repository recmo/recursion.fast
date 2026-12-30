import RadiusStage
import RadiusBudget

namespace RadiusShorten
open Finset
open scoped Classical
noncomputable section

/-- A distribution on sets of already exposed equations. -/
structure Draw {ι : Type} (E : Finset ι) where
  wt : Finset ι → ℝ
  pos : ∀ J, 0 ≤ wt J
  budget : ∑ J ∈ E.powerset, wt J ≤ 1

variable {α ι : Type} {E : Finset ι}

def Draw.expect (d : Draw E) (pay : Finset ι → ℝ) :=
  ∑ J ∈ E.powerset, d.wt J * pay J

def coin (E : Finset ι) (I : Finset ι) : Draw E where
  wt J := if I = J then 1 else 0
  pos J := by split <;> simp
  budget := by
    rw [sum_ite_eq]
    split <;> simp

theorem coin_expect {I : Finset ι} (h : I ⊆ E) (pay : Finset ι → ℝ) :
    (coin E I).expect pay = pay I := by
  simp only [Draw.expect,coin,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_powerset.mpr h,ite_true]

def bindDraw (S : Finset α) (w : α → ℝ) (pos : ∀ a ∈ S, 0 ≤ w a)
    (budget : ∑ a ∈ S, w a ≤ 1) (child : α → Draw E) : Draw E where
  wt J := ∑ a ∈ S, w a * (child a).wt J
  pos J := sum_nonneg fun a ha => mul_nonneg (pos a ha) ((child a).pos J)
  budget := by
    rw [sum_comm]
    refine le_trans (sum_le_sum ?_) budget
    intro a ha
    rw [← mul_sum]
    exact mul_le_of_le_one_right (pos a ha) (child a).budget

theorem bind_expect (S : Finset α) (w : α → ℝ) (pos budget) (child : α → Draw E)
    (pay : Finset ι → ℝ) :
    (bindDraw S w pos budget child).expect pay =
      ∑ a ∈ S, w a * (child a).expect pay := by
  simp only [Draw.expect,bindDraw,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

def takeMask (E : Finset ι) (o : ℝ) (ho : 0 ≤ o) (c : ℕ)
    (child : Finset ι → Draw E) :=
  bindDraw (E.powersetCard c) (fun _ => mask o c E.card)
    (fun _ _ => by unfold mask; positivity)
    (subset_budget (Subset.refl E) c ho _ (fun _ _ => le_rfl)) child

def ordinaryDraw (E : Finset ι) (o : ℝ) (ho : 0 ≤ o) : Draw E where
  wt I := mask o I.card E.card
  pos _ := by unfold mask; positivity
  budget := (mask_budget E ho).le

def completeDraw (E I : Finset ι) : Draw E :=
  bindDraw (E \ I).powerset
    (fun J => extensionMass J.card (E \ (I ∪ J)).card)
    (fun _ _ => by
      unfold extensionMass
      have : (0:ℝ) ≤ 1-1/2^15 := by norm_num
      positivity)
    (extension_budget E I).le (fun J => coin E (I ∪ J))

theorem sumRows (rows : List Aux) (f : Aux → α → ℝ) (S : Finset α) (g : α → ℝ) :
    (∑ i ∈ S, (rows.map (fun a => f a i)).sum * g i) =
      (rows.map (fun a => ∑ i ∈ S, f a i * g i)).sum := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib,ih]

theorem sumMix (rows : List Aux) (f : α → ℝ) (l r : Aux → α → ℝ)
    (S : Finset α) (g : α → ℝ) :
    (∑ i ∈ S, mixture (f i) (fun a => l a i) (fun a => r a i) rows * g i) =
      mixture (∑ i ∈ S, f i*g i) (fun a => ∑ i ∈ S, l a i*g i)
        (fun a => ∑ i ∈ S, r a i*g i) rows := by
  simp only [mixture,div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,← sum_mul,add_mul,sum_add_distrib]
  rw [sumRows rows (fun a i => l a i+r a i)]
  simp only [add_mul,sum_add_distrib]

def mixDraw (rows : List Aux) (slots : 1+2*rows.length ≤ 64)
    (ordinary : Draw E) (l r : Aux → Draw E) : Draw E where
  wt I := mixture (ordinary.wt I) (fun a => (l a).wt I) (fun a => (r a).wt I) rows
  pos I := div_nonneg (add_nonneg (ordinary.pos I)
    (sum_bounds _ (fun a => add_nonneg ((l a).pos I) ((r a).pos I)) rows).1) (by norm_num)
  budget := by
    have h := sumMix rows ordinary.wt (fun a => (l a).wt) (fun a => (r a).wt)
      E.powerset (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    exact options_budget slots ordinary.budget (fun a => (l a).budget) (fun a => (r a).budget)

theorem mix_expect (rows : List Aux) (slots)
    (ordinary : Draw E) (l r : Aux → Draw E) (pay : Finset ι → ℝ) :
    (mixDraw rows slots ordinary l r).expect pay =
      mixture (ordinary.expect pay) (fun a => (l a).expect pay)
        (fun a => (r a).expect pay) rows :=
  sumMix rows ordinary.wt (fun a => (l a).wt) (fun a => (r a).wt) E.powerset pay

variable {A P : Type} [Fintype A] [Nonempty A]

def stopDraw (E : Finset ι) : Draw E := ⟨fun _ => 0,fun _ => le_rfl,by simp⟩

def ticket (E : Finset ι) (list : A → Finset P) (matchAt : A → P → Finset ι)
    (b : ℕ) (z : A × Fin (2^b)) : Draw E :=
  match draw b (list z.1) z.2 with
  | none => stopDraw E
  | some p => coin E (matchAt z.1 p)

def paddedDraw (E : Finset ι) (list : A → Finset P) (matchAt : A → P → Finset ι)
    (b : ℕ) : Draw E :=
  bindDraw univ (fun _ => (1:ℝ)/(Fintype.card A * (2:ℝ)^b))
    (fun _ _ => by positivity) (by
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,
        Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one_div,div_self (by positivity)])
    (ticket E list matchAt b)

theorem Draw.expect_nonneg (d : Draw E) {pay : Finset ι → ℝ}
    (h : ∀ J, 0 ≤ pay J) : 0 ≤ d.expect pay :=
  sum_nonneg (fun J _ => mul_nonneg (d.pos J) (h J))

theorem Draw.restrict_sum (S : Finset α) (w : α → ℝ) (pos budget)
    (child : α → Draw E) {pay : Finset ι → ℝ} (h : ∀ J, 0 ≤ pay J)
    {T : Finset α} (sub : T ⊆ S) {f : α → ℝ}
    (ok : ∀ a ∈ T, f a ≤ w a * (child a).expect pay) :
    ∑ a ∈ T, f a ≤ (bindDraw S w pos budget child).expect pay := by
  rw [bind_expect]
  apply le_trans (sum_le_sum ok)
  exact sum_le_sum_of_subset_of_nonneg sub
    (fun a ha _ => mul_nonneg (pos a ha) ((child a).expect_nonneg h))

omit [Fintype A] [Nonempty A] in
theorem ticket_hit (list : A → Finset P) (matchAt : A → P → Finset ι)
    {b : ℕ} (z : A × Fin (2^b)) {p : P}
    (hit : draw b (list z.1) z.2 = some p)
    (inside : matchAt z.1 p ⊆ E) (pay : Finset ι → ℝ) :
    (ticket E list matchAt b z).expect pay = pay (matchAt z.1 p) := by
  rw [ticket,hit]
  exact coin_expect inside pay

theorem draw_mem {b : ℕ} {L : Finset P} {i : Fin (2^b)} {p : P}
    (hit : draw b L i = some p) : p ∈ L := by
  unfold draw at hit
  split at hit
  · obtain ⟨v,_,eq⟩ := Option.map_eq_some_iff.mp hit
    exact eq ▸ v.property
  · contradiction

end
end RadiusShorten
