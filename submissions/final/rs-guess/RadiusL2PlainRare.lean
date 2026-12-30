import RadiusL2PlainPrice

namespace RadiusL2.Plain
open Finset RadiusShorten RadiusHistory.Deletion
open scoped Classical
noncomputable section

variable {ι F V : Type} [Fintype ι] [Field F] [Fintype F] [AddCommGroup V] [Module F V]

theorem rare {T : Trial} (B : Bill T.n) (field : Fintype.card F = 2^64)
    (degree : B.R.p.k = 101) {b c r : ℝ} {l h d : ℕ → ℝ}
    (method : T.method = .trimmed b c r l h d)
    (price_eq : B.p = price b c r) (hb : T.base ≤ B.base (Fintype.card ι)) :
    Rare V ι F T := by
  apply test B.v B.R field (q:=fun i => B.q i.val)
    (by rw [B.mass]; exact B.positive.le) (fun i => B.nonnegative i i.isLt)
  intro x hx
  obtain ⟨α,s,f,A,ok,size,_,_,fail⟩ := (mem_filter.mp hx).2
  unfold Trial.bounded at fail
  push Not at fail
  obtain ⟨S,_,xs,len,_,high⟩ := fail
  unfold Trial.realized at high
  rw [method] at high
  change 280 < T.base + trimPay b c r (retain s xs) at high
  have exists_f : ∃ f : α → Fin B.R.p.k → V, Agrees x s f := by
    rw [degree]
    exact ⟨f,ok⟩
  obtain ⟨g,agree⟩ := exists_f
  apply B.score agree size xs len
  rw [degree,price_eq,Nat.cast_ofNat,← trim_eq]
  exact high.trans_le (add_le_add hb le_rfl)

end
end RadiusL2.Plain
#print axioms RadiusL2.Plain.rare
