import RadiusPairTicket

namespace RadiusHistory.AuxDebit.PairCheck.Ticket
open RadiusShorten
noncomputable section

variable (B : Batch) (w : Ticket) (sound : Sound B.p) (h : B.Checks) (ok : w.Checks B)
include sound ok

theorem certified : (w.design B h).Valid w.r := by
  have slot := w.slots B sound h ok
  obtain ⟨hu,hv,hd,ha,ht,hz,high,pair,late,rate,_,p,o,_⟩ := ok
  have hn := Nat.add_pos_left hu w.v
  have f := scaled_bound (by positivity) (Nat.add_pos_left h.1 _) (sound _ _ _ h.2.2.2.2.2.2.1)
  rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add] at f
  have rank := inverse_rank_price h.1 (sound _ _ _ h.2.2.2.2.2.2.2)
  have pd := Nat.cast_pos (α:=ℝ) |>.mpr hd
  refine ⟨div_pos (Nat.cast_pos.mpr ha) pd,div_pos (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr hn),
    (div_lt_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_lt.mpr (by omega)),?_,rank,f,
    ?_,?_,?_,?_,rate,slot.1,slot.2⟩
  · change 0 < Mask.normal (w.a/(w.d:ℝ)) w.r.t
    rw [Mask.normal_eq hd ht hz]
    positivity
  · have le : (B.rank:ℝ)+B.factor ≤ 64*U := by exact_mod_cast h.2.2.2.2.1
    norm_num [design,biasedLog,scaledLog,U] at le ⊢
    linarith
  · have le : 64*(U:ℝ) ≤ (B.rank:ℝ)+B.factor+w.r.C := by exact_mod_cast high
    norm_num [design,biasedLog,scaledLog,U,S] at le ⊢
    linarith
  · have price := biased_bound (show 0 < Mask.numerator w.u w.d w.a w.r.t by
      unfold Mask.numerator; positivity) (Nat.mul_pos hv hz) (sound _ _ _ p)
    simp only [design,Design.odds,Mask.ratio hu hv hd ht hz]
    apply le_trans _ (add_le_add le_rfl price)
    have le : (w.r.A:ℝ)+64*U ≤ (B.factor:ℝ)+w.pair := by exact_mod_cast pair
    norm_num [biasedLog,scaledLog,U,S] at le ⊢
    linarith
  · have price := biased_bound ha hd (sound _ _ _ o)
    apply le_trans _ (add_le_add le_rfl price)
    have le : (w.r.C:ℝ)+w.r.β+B.rank ≤ w.odds := by exact_mod_cast late
    norm_num [design,biasedLog,scaledLog,U,S] at le ⊢
    linarith

include h in
theorem priced :
    Priced w.r (Design.protocol (w.certified B sound h ok)) B.n B.p.k B.m := by
  obtain ⟨hu,hv,_,_,_,_,_,_,_,_,empty,_,_,_,_,_,fee⟩ := ok
  have pn := Nat.add_pos_left hu w.v
  have price := biased_bound hv pn (sound _ _ _ empty)
  have eq : 1-(w.design B h).q = (w.v:ℝ)/↑(w.u+w.v:ℕ) := by
    change 1-(w.u:ℝ)/↑(w.u+w.v:ℕ) = _
    push_cast
    field_simp
    ring
  apply Design.priced _ le_rfl
  rw [eq]
  apply le_trans _ (sub_le_sub (sub_le_sub (sub_le_sub
    (mul_le_mul_of_nonneg_left price (Nat.cast_nonneg _)) le_rfl) le_rfl) le_rfl)
  unfold feeOK at fee
  have le := (Int.cast_le (R := ℝ)).mpr fee
  push_cast at le
  norm_num [design,Batch.rates,Batch.m,biasedLog,scaledLog,U,S,M] at le ⊢
  linarith only [le]

end
end RadiusHistory.AuxDebit.PairCheck.Ticket
#print axioms RadiusHistory.AuxDebit.PairCheck.Ticket.priced
