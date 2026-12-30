import RadiusL2InterpBound

namespace RadiusL2.Interpolation
open Finset RadiusShorten
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {F V : Type} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V]

theorem rare {T : Trial} (P : Interpolation T.n)
    (rate : (Fintype.card F : ℝ) = P.fee * P.ρ)
    {inside price : ℝ} (method : T.method = .interpolate inside price)
    (hb : T.base ≤ P.fixed (Fintype.card ι)) (hi : inside ≤ P.cost)
    (pr : price ≤ bits P.b + bits (factor F 101 P.fee) - bits P.a) :
    Rare V ι F T := by
  apply (P.under (V:=V) (ι:=ι) rate).tail (P.experiment_nn (V:=V))
  intro x hx
  obtain ⟨α,s,f,A,ok,_,_,_,fail⟩ := (mem_filter.mp hx).2
  unfold Trial.bounded at fail
  push Not at fail
  obtain ⟨S,hS,xs,len,mem,high⟩ := fail
  unfold Trial.realized at high
  rw [method] at high
  obtain ⟨R⟩ := record_exists s xs len
  apply P.large R S ok _ hb hi pr high
  intro a
  have e := per_label A (R.label a) (mem _ (R.mem a))
  rcases hS with rfl|rfl
  · exact e.1
  exact e.2

end
end RadiusL2.Interpolation
#print axioms RadiusL2.Interpolation.rare
