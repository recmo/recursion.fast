import RadiusHistory
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace RadiusHistory
open Finset Filter Topology
noncomputable section

def Expansion (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ r : ℝ → ℝ, Continuous r ∧ r 0 = b ∧ ∀ t, f t = 1+t*a+t^2/2*r t

namespace Expansion
variable {f g : ℝ → ℝ} {a b c d : ℝ}

theorem linear (a : ℝ) : Expansion (fun t => 1+t*a) a 0 :=
  ⟨fun _ => 0,continuous_const,rfl,fun _ => by ring⟩

theorem mul (p : Expansion f a b) (q : Expansion g c d) :
    Expansion (fun t => f t*g t) (a+c) (b+d+2*a*c) := by
  obtain ⟨r,hr,r0,hf⟩ := p
  obtain ⟨s,hs,s0,hg⟩ := q
  refine ⟨fun t => r t+s t+2*(a+t/2*r t)*(c+t/2*s t),by fun_prop,?_,?_⟩
  · simp [r0,s0]
  · intro t
    dsimp only
    rw [hf,hg]
    ring

theorem power (p : Expansion f a b) (n : ℕ) :
    Expansion (fun t => f t^n) (n*a) (n*b + n*((n:ℝ)-1)*a^2) := by
  induction n with
  | zero => simpa using linear 0
  | succ n ih =>
    simp_rw [pow_succ (f _),Nat.cast_succ]
    convert ih.mul p using 1 <;> ring

theorem product {ι : Type} (s : Finset ι) (g : ι → ℝ) (A : ℕ) :
    Expansion (fun t => ∏ i ∈ s, (1+t*g i)^A)
      (A * ∑ i ∈ s, g i) ((A * ∑ i ∈ s, g i)^2 - A * ∑ i ∈ s, (g i)^2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using linear 0
  | @insert i s hi ih =>
    simp_rw [prod_insert hi,sum_insert hi]
    convert (((linear (g i)).power A).mul ih) using 1 <;> ring

theorem mean {α : Type} [Fintype α] (w : α → ℝ) (mass : ∑ i, w i = 1)
    (F : α → ℝ → ℝ) (x y : α → ℝ) (e : ∀ i, Expansion (F i) (x i) (y i)) :
    Expansion (fun t => avg w (fun i => F i t)) (avg w x) (avg w y) := by
  unfold Expansion at e
  choose r hr r0 hf using e
  refine ⟨fun t => avg w (fun i => r i t),?_,?_,?_⟩
  · unfold avg
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (hr i)
  · simp only [r0]
  · intro t
    simp_rw [hf]
    unfold avg
    simp only [mul_add,mul_one,sum_add_distrib,mass,mul_sum]
    simp_rw [mul_left_comm (w _) t, mul_left_comm (w _) (t^2/2)]

theorem compare (p : Expansion f a b) (q : Expansion g a d)
    (e : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ g t) : b ≤ d := by
  obtain ⟨r,hr,r0,hf⟩ := p
  obtain ⟨s,hs,s0,hg⟩ := q
  rw [← r0,← s0]
  apply le_of_tendsto_of_tendsto (hr.continuousWithinAt (s := Set.Ioi 0))
    (hs.continuousWithinAt (s := Set.Ioi 0))
  filter_upwards [e,self_mem_nhdsWithin] with t he ht
  have pos : 0 < t := ht
  rw [hf,hg] at he
  exact le_of_mul_le_mul_left (le_of_add_le_add_left he) (by positivity)
end Expansion

variable {α ι : Type} [Fintype α] [Fintype ι]

theorem quadratic_bound (s : α → Finset ι) (w : α → ℝ) (p : ι → ℝ)
    (mw : ∑ i, w i = 1) (mp : ∑ i, p i = 1) (g : ι → ℝ)
    (A B m : ℕ) (hA : 0 < A) (hB : 0 < B)
    (hits : ∀ f : ι → ℝ,
      avg w (fun u => ∑ j ∈ s u, f j) = m * avg p f)
    (test : ∀ᶠ t in 𝓝[>] (0:ℝ),
      (avg w (fun u => ∏ j ∈ s u, (1+t*g j)^A))^B ≤
      (avg p (fun j => (1+t*g j)^(m*B)))^A) :
    (A:ℝ) * avg w (fun u => ((∑ j ∈ s u, g j) - m*avg p g)^2) ≤
      B*m^2*(avg p (fun j => (g j)^2) - (avg p g)^2) := by
  let S := fun u => ∑ j ∈ s u, g j
  let T := fun u => ∑ j ∈ s u, g j^2
  have left := (Expansion.mean w mw _ _ _ (fun u => Expansion.product (s u) g A)).power B
  have right := (Expansion.mean p mp _ _ _
    (fun j => (Expansion.linear (g j)).power (m*B))).power A
  have l2 : avg w (fun u => ((A:ℝ)*S u)^2 - A*T u) =
      (A:ℝ)^2*avg w (fun u => (S u)^2) - A*(m*avg p (fun j => g j^2)) := by
    simp_rw [mul_pow]
    rw [Law.avg_sub,Law.avg_mul,Law.avg_mul]
    exact congrArg (fun z => _ - (A:ℝ)*z) (hits (fun j => g j^2))
  change Expansion _ (B * avg w (fun u => A * S u))
    (B * avg w (fun u => ((A:ℝ)*S u)^2 - A*T u) +
    B*((B:ℝ)-1)*(avg w (fun u => A * S u))^2) at left
  have hs : avg w S = m*avg p g := hits g
  rw [l2,Law.avg_mul,hs] at left
  simp only [mul_zero,zero_add,Nat.cast_mul] at right
  rw [Law.avg_mul,Law.avg_mul] at right
  rw [show (B:ℝ)*(A*(m*avg p g)) = A*(m*B*avg p g) by ring] at left
  have bound := left.compare right test
  have sq := center mw S 0
  simp only [sub_zero,hs] at sq
  rw [sq] at bound
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < A*B by positivity)
  change _ * ((A:ℝ) * avg w (fun u => (S u - m*avg p g)^2)) ≤ _
  linarith only [bound]

open scoped Classical

def mark (s : α → Finset ι) (u : α) (j : ι) : ℝ := if j ∈ s u then 1 else 0
def frequency (w : α → ℝ) (s : α → Finset ι) (j : ι) := avg w (fun u => mark s u j)
def siteLaw (w : α → ℝ) (s : α → Finset ι) (m : ℕ) (j : ι) := frequency w s j / m

theorem hit_sum (w : α → ℝ) (s : α → Finset ι) {m : ℕ} (hm : 0 < m)
    (f : ι → ℝ) :
    avg w (fun u => ∑ j ∈ s u, f j) = m * avg (siteLaw w s m) f := by
  have rep (u : α) : ∑ j ∈ s u, f j = ∑ j, mark s u j * f j := by
    simp [mark,ite_mul]
  simp_rw [rep]
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  unfold siteLaw frequency avg
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

structure PolynomialLaw (α ι : Type) [Fintype α] [Fintype ι] where
  s : α → Finset ι
  w : α → ℝ
  m : ℕ
  A : ℕ
  B : ℕ
  pos : ∀ a, 0 < w a
  mass : ∑ u, w u = 1
  size : ∀ u, (s u).card = m
  hm : 0 < m
  hA : 0 < A
  hB : 0 < B
  test : ∀ g : ι → ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
    (avg w (fun u => ∏ j ∈ s u, (1+t*g j)^A))^B ≤
    (avg (siteLaw w s m) (fun j => (1+t*g j)^(m*B)))^A

namespace PolynomialLaw
variable (P : PolynomialLaw α ι)

theorem site_mass : ∑ j, siteLaw P.w P.s P.m j = 1 := by
  have h := hit_sum P.w P.s P.hm (fun _ => 1)
  simp only [avg,sum_const,nsmul_eq_mul,P.size,mul_one,← sum_mul,P.mass,one_mul] at h
  exact mul_left_cancel₀ (by exact_mod_cast P.hm.ne' : (P.m:ℝ) ≠ 0)
    (h.symm.trans (mul_one _).symm)

def law : Law α ι where
  w := P.w
  p := siteLaw P.w P.s P.m
  mass := P.mass
  pos := P.pos
  bit := mark P.s
  binary := by intro u j; unfold mark; split <;> simp
  eta := (P.B:ℝ)/P.A
  variance := by
    intro b
    let y := frequency P.w P.s
    let g := fun j => y j * b j
    let p := siteLaw P.w P.s P.m
    let D := fun u => avg p (fun j => b j * (mark P.s u j - y j))
    have hm : (0:ℝ) < P.m := by exact_mod_cast P.hm
    have ha : (0:ℝ) < P.A := by exact_mod_cast P.hA
    have eq (u : α) : (∑ j ∈ P.s u, g j) - P.m * avg p g = P.m * D u := by
      have rep : ∑ j ∈ P.s u, g j = ∑ j, mark P.s u j * g j := by
        simp [mark,ite_mul]
      rw [rep]
      unfold D avg
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      change mark P.s u j * (y j*b j) - P.m*(y j/P.m * (y j*b j)) =
        P.m * (y j/P.m * (b j * (mark P.s u j - y j)))
      field_simp
    have h := quadratic_bound P.s P.w p P.mass P.site_mass g P.A P.B P.m P.hA P.hB
      (hit_sum P.w P.s P.hm) (P.test g)
    simp_rw [eq,mul_pow] at h
    rw [Law.avg_mul] at h
    change avg P.w (fun u => D u ^ 2) ≤ (P.B:ℝ) / P.A * avg p (fun j => (g j)^2)
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (P.m:ℝ)^2 by positivity)
    have hb : (0:ℝ) ≤ P.B := Nat.cast_nonneg _
    linarith only [h, mul_nonneg (mul_nonneg hb (sq_nonneg (P.m:ℝ))) (sq_nonneg (avg p g))]

end PolynomialLaw
end
end RadiusHistory
#print axioms RadiusHistory.PolynomialLaw.law
