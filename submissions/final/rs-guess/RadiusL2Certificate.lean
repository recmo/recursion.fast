import RadiusL2Components

namespace RadiusL2
open Finset RadiusShorten
open scoped Classical
noncomputable section

def pairPrice {t : ℕ} (P : PairPrior t) (fee : ℝ) :=
  bits P.b + bits ((2:ℝ)^64/(101+fee)) - bits P.a

/-- All rank and probability obligations for a single trial are reduced
to inequalities between its parameters. -/
inductive Priced (T : Trial) : Prop where
  | interpolate (A : Interpolation T.n) {inside price : ℝ}
      (method : T.method = .interpolate inside price)
      (rate : (2:ℝ)^64 = A.fee*A.ρ)
      (hb : T.base ≤ A.fixed 2752512) (hi : inside ≤ A.cost)
      (pr : price ≤ pairPrice A.toPairPrior A.fee)
  | stars (B : PairPrior T.n) (ρ fee : ℝ) (one : 1 ≤ ρ) (positive : 0 < fee)
      (C : Fin 3 → Component) (cap : B.a+T.n.choose 2*B.b + ∑ i, (C i).w ≤ 1)
      {X price : ℝ} {rs : List OptionRate}
      (method : T.method = .stars X price rs)
      (rate : (2:ℝ)^64 = fee*ρ)
      (hb : T.base ≤ (Stars.ofComponents B ρ fee one positive C cap).fixed 2752512)
      (hx : bits ρ ≤ X) (pr : price ≤ pairPrice B fee)
      (costs : ∀ r ∈ rs, ∃ i, (C i).covers T.n B.a ρ r)
  | trimmed {b c r : ℝ} {l h d : ℕ → ℝ} (A : Plain.Pricing T.n b c r)
      (method : T.method = .trimmed b c r l h d)
      (hb : T.base ≤ A.base 2752512)

variable {ι F V : Type} [Fintype ι] [Field F] [Fintype F] [AddCommGroup V] [Module F V]

theorem Priced.rare {T : Trial} (h : Priced T)
    (n : Fintype.card ι = 2752512) (field : Fintype.card F = 2^64) : Rare V ι F T := by
  have eq : (Fintype.card F:ℝ) = 2^64 := by exact_mod_cast field
  cases h with
  | interpolate A method rate hb hi pr =>
    exact A.rare (eq.trans rate) method (by rw [n]; exact hb) hi
      (by simpa only [factor,eq,Nat.cast_ofNat,pairPrice] using pr)
  | stars B ρ fee one pos C cap method rate hb hx pr costs =>
    apply Stars.rare (Stars.ofComponents B ρ fee one pos C cap) (eq.trans rate) method
      (by rw [n]; exact hb) hx
    · simpa only [factor,eq,Nat.cast_ofNat,pairPrice,Stars.ofComponents] using pr
    intro r hr
    obtain ⟨i,hi⟩ := costs r hr
    exact Stars.covers i hi
  | trimmed A method hb =>
    exact A.rare field method (by rw [n]; exact hb)

structure Certificate where
  trials : Fin 326 → Trial
  prices : ∀ t, Priced (trials t)
  cover : Cover trials

theorem Certificate.probability [Fintype V] (C : Certificate)
    (n : Fintype.card ι = 2752512) (field : Fintype.card F = 2^64) :
    ((failures V ι F).card : ℝ)*2^280 ≤ 326*(Fintype.card (ι → F):ℝ) := by
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using
    list_probability V ι F n C.cover (fun t => (C.prices t).rare n field)

end
end RadiusL2
#print axioms RadiusL2.Certificate.probability
