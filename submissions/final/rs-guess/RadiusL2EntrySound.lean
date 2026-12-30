import RadiusL2FastRound

namespace RadiusL2.Numeric
open RadiusCollect RadiusShorten
noncomputable section

theorem schedule_low {ps : List Piece} (ok : ps.all (fun P => decide (14900000 ≤ P.d)) = true)
    (j : ℕ) : 149/1000 ≤ schedule ps j := by
  induction ps with
  | nil => norm_num [schedule]
  | cons P ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [schedule]
    split
    · have h : (14900000:ℝ) ≤ P.d := by exact_mod_cast ok.1
      unfold point D
      norm_num
      linarith
    exact ih ok.2

theorem pair_score {t : ℕ} (ht : 2 ≤ t) (w : ℕ) {p : ℤ} (hp : 2*(U:ℤ) ≤ p)
    (base : ℝ) (g : ℝ → ℝ) :
    Bounded (score base (scale w t) (pairGain (val p) t) g)
      (fun a b => penalty a b w t (t-2) p) := by
  apply bounded_score ht _ _ ((by positivity : 0 ≤ 2*(U:ℤ)).trans hp)
  intro s
  rw [mul_assoc (val p),mul_assoc (val p)]
  apply s.pair_good
  apply (le_div_iff₀ (by norm_num [RadiusShorten.U] : (0:ℝ) < U)).mpr
  exact_mod_cast hp

theorem Entry.exists_trial {N l h : ℕ} (hn : 0 < N) (hl : l ≤ D) (hh : h ≤ D)
    {e : Entry} (ok : e.valid = true) : ∃ T, e.sound N l h T ∧ (e.extra → Bounded T.payoff (fun a b => Entry.loss a b e)) := by
  have pos : (0:ℝ) < N := by exact_mod_cast hn
  cases e with
  | interp w I =>
    obtain ⟨hi,hp⟩ : I.valid ∧ I.inside ≤ 0 := of_decide_eq_true ok
    refine ⟨I.trial N _ pos (scale_nn w I.t), ⟨Inter.priced hi _ _ _ _, rfl,
      fun _ _ _ => Inter.active (Inter.good hi),?_⟩,?_⟩
    · intro p x y z c px
      exact reward_le (a:=pairGain (val I.price) I.t) (b:=fun _ => val I.inside)
        (z:=z) (p:=side p) hi.1 hn 65 w I.fixed_le (Inter.pay_le hi hp c (px w I rfl))
    intro extra
    simp only [Trial.payoff,Inter.trial,Entry.loss]
    exact pair_score hi.1 w (p:=I.price) extra _ _
  | cloud w C =>
    have hc : C.valid := of_decide_eq_true ok
    refine ⟨Cloud.trial hc N _ pos (scale_nn w C.t), ⟨Cloud.priced hc _ _ _ _, rfl,
      fun z _ _ => Cloud.usable hc _ _ _ _ z,?_⟩,?_⟩
    · intro p x y z c _
      exact reward_le (a:=pairGain (val C.price) C.t)
        (b:=offer (val C.price) C.t (Cloud.options hc)) (z:=z) (p:=side p)
        hc.1 hn 83 w C.fixed_le (Cloud.pay_le hc c p)
    intro extra
    simp only [Trial.payoff,Cloud.trial,Entry.loss]
    exact pair_score hc.1 w (p:=C.price) extra _ _
  | mask w M ps =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hm,ht⟩,j⟩ := ok
    refine ⟨M.trial N _ pos (scale_nn w M.t) (fun i => nextHit i (point l))
      (fun i => nextHit i (point h)) (schedule ps), ⟨Mask.priced hm _ _ _ _ _ _ _,rfl,
      fun z lz zh => Mask.active hm _ _ _ _ (point_valid hl).1 lz zh (point_valid hh).2
        (fun i _ => schedule_pos j i),?_⟩,?_⟩
    · intro p x y z c _
      let f := trimSite M.t (val Mask.beta) (val M.pair) (val M.clip) (error N)
        (fun i => nextHit i (point l)) (fun i => nextHit i (point h)) (schedule ps)
      exact reward_le (a:=fun z => f z 0) (b:=fun z => f z 1) (z:=z) (p:=side p)
        ht hn 132 w (le_refl (val M.base)) (Mask.pay_le hm hn hl hh j c p)

    intro extra
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,a,b,_⟩ := hm
    have B : 0 ≤ Mask.beta := by decide
    simp only [Trial.payoff,Mask.trial,Entry.loss]
    apply bounded_score ht w 0 (p:=M.pair+2*Mask.beta+3*M.clip) (by positivity)
    intro s
    rw [pow_zero,mul_one,val_add,val_add,show val (2*Mask.beta) = 2*val Mask.beta by norm_num [val]; ring,show val (3*M.clip) = 3*val M.clip by norm_num [val]; ring]
    exact s.trim_good M.t (val_nn B) (val_nn a) (val_nn b) _ _ _ _
      (fun i => (next_le i (point_valid hl)).1.trans (next_le i (point_valid hl)).2)
      (schedule_low extra)

end
end RadiusL2.Numeric
#print axioms RadiusL2.Numeric.Entry.exists_trial
