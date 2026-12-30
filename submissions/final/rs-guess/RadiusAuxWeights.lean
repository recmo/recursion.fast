import RadiusAuxInteger

namespace RadiusHistory.AuxDebit
open Finset
noncomputable section

/-- Only the true mean has to be nonnegative. The lower estimate may be signed. -/
theorem reprice {w v t : ℕ} (ht : 0 < t) {actual estimate : ℝ}
    (nn : 0 ≤ actual) (bound : estimate ≤ actual) :
    (↑(w*v/t:ℕ):ℝ)*estimate ≤ (w:ℝ)*v/t*actual := by
  have p : (↑(w*v/t:ℕ):ℝ) ≤ (w:ℝ)*v/t := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self (w*v) t
  exact (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right p nn)

structure Trial where
  t : ℕ
  R : ℝ
  V : ℝ
  J : ℝ
  fee : ℝ
  r : ℝ

namespace Trial

variable (q : Trial) (a δ e s d : ℝ) (c b : ℕ)

def Valid :=
  (q.t = c ∨ b ≤ q.t) ∧ 0 ≤ q.R ∧ 0 ≤ q.V ∧ 0 ≤ q.J ∧
  0 ≤ q.r ∧ q.r ≤ 1 ∧ (q.t ≤ b → q.r = 0)

def cash :=
  q.fee - q.J*δ + if q.t = c then 0 else
    q.J*(((q.t:ℝ)-c-1)*a-((q.t:ℝ)-c)*d)

def upper := if q.t = c then 0 else q.J*(((b:ℝ)-c-1)+((q.t:ℝ)-b)*q.r)
def left := if q.t = c then q.J else 0
def right := if q.t = c then 0 else q.J*(1-q.r)
def rate := q.V + q.J*q.r

theorem signs (lt : c < b) (ok : q.Valid c b) :
    0 ≤ q.upper c b ∧ 0 ≤ q.right c ∧ 0 ≤ q.rate := by
  obtain ⟨side,_,v,j,r,cap,_⟩ := ok
  refine ⟨?_,?_,add_nonneg v (mul_nonneg j r)⟩
  · unfold upper
    split
    · exact le_rfl
    · have h : b ≤ q.t := side.resolve_left (by assumption)
      have lo : (c:ℝ)+1 ≤ b := by exact_mod_cast lt
      exact mul_nonneg j (add_nonneg (by linarith only [lo]) (mul_nonneg
        (sub_nonneg.mpr (by exact_mod_cast h)) r))
  · unfold right
    split
    · exact le_rfl
    · exact mul_nonneg j (sub_nonneg.mpr cap)

theorem identity {V : ℝ} (g : Blocks V) (h : ℕ → ℝ) (pair : ℕ → ℝ)
    (lt : c < b) (ok : q.Valid c b)
    (ec : g.early.c = e) (es : g.early.s = s)
    (lc : g.late.c = d) (ls : g.late.s = q.r) (zero : g.zero = d) :
    q.fee + q.R*pair q.t + q.V*tailSum h q.t +
      q.J*(markBound h a c b q.t + g.gain h c b q.t - δ) =
    q.cash a δ d c - q.J*(c*e) + q.J*(c*s)*h c - q.upper c b * h b +
      (q.left c-q.J*s)*tailSum h c + q.right c*tailSum h b +
      (q.R*pair q.t + q.rate*tailSum h q.t) := by
  rcases ok.1 with hq|hq
  · have off := ok.2.2.2.2.2.2 (by omega)
    simp only [markBound,Blocks.gain,cash,upper,left,right,rate,hq,le_refl,
      min_self,ite_true,ec,es,off]
    ring
  · have ne : q.t ≠ c := by omega
    have le : c ≤ q.t := by omega
    simp only [markBound,Blocks.gain,cash,upper,left,right,rate,ne,
      ite_eq_right (show ¬ q.t ≤ c by omega),min_eq_right le,ite_false,ec,es,lc,ls,zero]
    ring

end Trial

variable {ι : Type} (I : Finset ι) (q : ι → Trial) (a δ e s d : ℝ) (c b : ℕ)

def columns (H B Dc Db : ℝ) (pair mark : ℕ → ℝ) :=
  let J := ∑ i ∈ I, (q i).J
  (∑ i ∈ I, (q i).cash a δ d c) - J*(c*e) + J*(c*s)*H -
    (∑ i ∈ I, (q i).upper c b)*B +
    ((∑ i ∈ I, (q i).left c)-J*s)*Dc + (∑ i ∈ I, (q i).right c)*Db +
    ∑ i ∈ I, ((q i).R*pair (q i).t + (q i).rate*mark (q i).t)

theorem collected {V : ℝ} (g : ι → Blocks V) (h : ℕ → ℝ) (pair : ℕ → ℝ)
    (lt : c < b) (ok : ∀ i ∈ I, (q i).Valid c b)
    (ec : ∀ i ∈ I, (g i).early.c = e) (es : ∀ i ∈ I, (g i).early.s = s)
    (lc : ∀ i ∈ I, (g i).late.c = d) (ls : ∀ i ∈ I, (g i).late.s = (q i).r)
    (zero : ∀ i ∈ I, (g i).zero = d) :
    (∑ i ∈ I, ((q i).fee + (q i).R*pair (q i).t + (q i).V*tailSum h (q i).t +
      (q i).J*(markBound h a c b (q i).t + (g i).gain h c b (q i).t - δ))) =
    columns I q a δ e s d c b (h c) (h b) (tailSum h c) (tailSum h b) pair (tailSum h) := by
  unfold columns
  simp only [sum_mul,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i hi => (q i).identity a δ e s d c b (g i) h pair lt
    (ok i hi) (ec i hi) (es i hi) (lc i hi) (ls i hi) (zero i hi)

theorem directed (lt : c < b) (ok : ∀ i ∈ I, (q i).Valid c b) (hs : 0 ≤ s)
    {H B Dc Db H' B' Dc' Db' : ℝ} {p m p' m' : ℕ → ℝ}
    (hH : H ≤ H') (hB : B' ≤ B) (hDb : Db ≤ Db')
    (hDc : let w := (∑ i ∈ I, (q i).left c)-(∑ i ∈ I, (q i).J)*s
           w*Dc ≤ w*Dc')
    (hp : ∀ i ∈ I, p (q i).t ≤ p' (q i).t) (hm : ∀ i ∈ I, m (q i).t ≤ m' (q i).t) :
    columns I q a δ e s d c b H B Dc Db p m ≤
      columns I q a δ e s d c b H' B' Dc' Db' p' m' := by
  have sign (i) (hi : i ∈ I) := (q i).signs c b lt (ok i hi)
  have pay : 0 ≤ ∑ i ∈ I, (q i).J := sum_nonneg fun i hi => (ok i hi).2.2.2.1
  unfold columns
  refine add_le_add (add_le_add (add_le_add (sub_le_sub ?_ ?_) hDc) ?_) ?_
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hH (by positivity))
  · exact mul_le_mul_of_nonneg_left hB (sum_nonneg fun i hi => (sign i hi).1)
  · exact mul_le_mul_of_nonneg_left hDb (sum_nonneg fun i hi => (sign i hi).2.1)
  · exact sum_le_sum fun i hi => add_le_add
      (mul_le_mul_of_nonneg_left (hp i hi) (ok i hi).2.1)
      (mul_le_mul_of_nonneg_left (hm i hi) (sign i hi).2.2)

theorem draws_nonneg {α κ : Type} [Fintype α] [Fintype κ] (L : Law α κ)
    (n : ℕ) (f : κ → ℕ → ℝ) (nn : ∀ j k, 0 ≤ f j k)
    (pay : (κ → ℝ) → ℝ) (hp : ∀ g, (∀ j, 0 ≤ g j) → 0 ≤ pay g) :
    0 ≤ L.draws n f pay := by
  induction n generalizing f with
  | zero => exact hp _ (fun j => nn j 0)
  | succ n ih =>
    rw [Law.draws]
    apply sum_nonneg
    intro i _
    apply mul_nonneg (L.pos i).le
    apply ih
    intro j k
    unfold Law.shift
    split <;> apply nn

theorem clip_reprice {α κ : Type} [Fintype α] [Fintype κ]
    (P : Maximum α κ) (ha : 0 ≤ a) {w v t : ℕ} (ht : 0 < t)
    (lt : c < b) (side : t = c ∨ b ≤ t)
    (hc : avg P.p (P.polynomial.law.tail c 2) ≤ a)
    (hb : a ≤ avg P.p (P.polynomial.law.tail b 2))
    (hδ : 0 ≤ δ) (cost : P.polynomial.law.eta ≤ δ^2)
    (g : κ → Blocks (P.polynomial.law.eta/4))
    (cover : ∀ j, (g j).Covers (fun i => P.polynomial.law.tail i 2 j) c b t) :
    (↑(w*v/t:ℕ):ℝ) * (avg P.p (fun j =>
      let h := fun i => P.polynomial.law.tail i 2 j
      markBound h a c b t + (g j).gain h c b t) - δ) ≤
      (w:ℝ)*v/t * ∑ i ∈ range t, reward P a i := by
  apply reprice ht _ (two_blocks P a δ c b t lt (by omega) hc hb hδ cost g cover)
  apply sum_nonneg
  intro i _
  unfold reward
  apply draws_nonneg
  · intro j k
    unfold Law.threshold
    split <;> norm_num
  · intro f nn
    exact sum_nonneg fun u _ => mul_nonneg (P.pos u).le (le_min
      (div_nonneg (sum_nonneg fun j _ => nn j) (Nat.cast_nonneg _)) ha)

end
end RadiusHistory.AuxDebit
#print axioms RadiusHistory.AuxDebit.collected
#print axioms RadiusHistory.AuxDebit.directed
#print axioms RadiusHistory.AuxDebit.clip_reprice
