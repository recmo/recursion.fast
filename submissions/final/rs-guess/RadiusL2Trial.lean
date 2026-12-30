import RadiusL2Trimmed

namespace RadiusL2
open Finset RadiusHistory RadiusHistory.Deletion RadiusShorten RadiusCollect
open scoped Classical
noncomputable section

inductive Method where
  | interpolate (inside price : ℝ)
  | stars (X price : ℝ) (rs : List OptionRate)
  | trimmed (b c r : ℝ) (l h d : ℕ → ℝ)

structure Trial where
  n : ℕ
  N : ℝ
  base : ℝ
  scale : ℝ
  method : Method
  pos : 0 < N
  hs : 0 ≤ scale

namespace Trial
variable (T : Trial)

def active (z : ℝ) : Prop :=
  match T.method with
  | .interpolate _ price => 0 ≤ price ∧ price + bits (T.n.choose 2) ≤ 64
  | .stars X price _ => 0 ≤ X ∧ 0 ≤ price ∧ price + bits (T.n.choose 2) ≤ 83
  | .trimmed b c r l h d => 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ r ∧ c+2*b+r ≤ 132 ∧
      (∀ i < T.n, l i ≤ nextHit i z) ∧ (∀ i < T.n, nextHit i z ≤ h i) ∧
      (∀ i < T.n, 0 < d i)

def debit (rate : ℝ) := 280+rate*590*T.n.choose 2/T.N

def payoff : ℝ → ℝ → ℝ :=
  match T.method with
  | .interpolate inside price =>
    score (T.base+T.n*bonus-T.debit 65) T.scale (pairGain price T.n) (fun _ => inside)
  | .stars X price rs =>
    score (T.base + -(X*T.n*(3341*101/10000)) - T.debit 83) T.scale
      (pairGain price T.n) (offer price T.n rs)
  | .trimmed b c r l h d =>
    let f := trimSite T.n b c r (2752512/(4*590*T.N)) l h d
    score (T.base-T.debit 132) T.scale (fun y => f y 0) (fun y => f y 1)

variable {α ι : Type} [Fintype ι] {s : α → Finset ι}

def realized (s : α → Finset ι) (S : Finset ι) (xs : List α) : ℝ :=
  match T.method with
  | .interpolate inside price =>
    T.base + S.card*inside + (xs.map (Selection.credit (s:=s) S)).sum +
      pay (outsidePair S price) (retain s xs)
  | .stars X price rs =>
    T.base + (xs.map (excessCost s S X)).sum + pay (prefixPay S price rs) (retain s xs)
  | .trimmed b c r _ _ _ => T.base + trimPay b c r (retain s xs)

def bounded (P : Selection s target) :=
  ∀ S, S = P.chosen.round.low ∨ S = P.chosen.round.high →
    ∀ xs : List α, xs.length = T.n → (∀ a ∈ xs, a ∈ P.A) → T.realized s S xs ≤ 280

theorem nonpositive [Fintype α] (P : Selection s target)
    (n : Fintype.card ι = 2752512) (size : ∀ a, (s a).card = 590)
    (overlap : ∀ a b, a ≠ b → (s a ∩ s b).card ≤ 101) (card : T.N ≤ P.A.card)
    (ok : T.active P.θ) (bound : T.bounded P) : P.value T.payoff ≤ 0 := by
  unfold active at ok
  unfold bounded realized at bound
  unfold payoff
  cases e : T.method with
  | interpolate inside price =>
    rw [e] at ok bound
    exact P.interpolate size T.pos card T.n T.base inside price T.scale T.hs ok.1 ok.2 bound
  | stars X price rs =>
    rw [e] at ok bound
    exact P.stars size T.pos card T.n T.base X price T.scale rs T.hs
      ok.1 ok.2.1 ok.2.2 bound
  | trimmed b c r l h d =>
    rw [e] at ok bound
    obtain ⟨hb,hc,hr,cap,hl,hh,hd⟩ := ok
    have result := P.trimmed size overlap hb hc hr cap T.pos card T.n T.base T.scale T.hs
      l h d hl hh hd (bound _ (.inl rfl))
    rw [n,Nat.cast_ofNat] at result
    exact result

end Trial
end
end RadiusL2
#print axioms RadiusL2.Trial.nonpositive
