import RadiusRepeat
import RadiusIndicator

namespace RadiusHistory.Deletion
open Finset
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] (P : Maximum α ι)

theorem exchange (w : α → ℝ) (n : ℕ) (g : α → List α → ℝ) :
    avg w (fun a => iid w n (g a)) = iid w n (fun xs => avg w (fun a => g a xs)) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    simp only [iid]
    rw [swap w w (fun a b => iid w n (fun xs => g a (b::xs)))]
    exact congrArg (avg w) (funext fun b => ih (fun a xs => g a (b::xs)))

def snapshot (s : α → Finset ι) (xs : List α) (f : ι → ℕ → ℝ) :=
  fun j => f j (count (xs.map s) j)

theorem history (n : ℕ) (f : ι → ℕ → ℝ) (pay : (ι → ℝ) → ℝ) :
    iid P.w n (fun xs => pay (snapshot P.s xs f)) = P.polynomial.law.draws n f pay := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [iid,Law.draws]
    apply congrArg (avg P.w)
    funext a
    rw [← ih]
    have rep (xs : List α) :
        snapshot P.s (a::xs) f = snapshot P.s xs (P.polynomial.law.shift f a) := by
      funext j
      change f j (count ((a::xs).map P.s) j) =
        if mark P.s a j = 1 then f j (count (xs.map P.s) j+1) else f j (count (xs.map P.s) j)
      by_cases h : j ∈ P.s a <;> simp [count,mark,h]
    simp_rw [rep]

theorem hit_eq (r : ℕ) (xs : List α) (a : α) :
    hits r (xs.map P.s) (P.s a) =
      P.m * P.fraction (snapshot P.s xs (Law.threshold r)) a := by
  have pm : (P.m:ℝ) ≠ 0 := by exact_mod_cast P.hm.ne'
  rw [Maximum.fraction,mul_div_cancel₀ _ pm]
  unfold hits
  rw [← show univ.filter (fun j => j ∈ P.s a) = P.s a by ext; simp, sum_filter]
  simp [snapshot,Law.threshold,ite_and]

def joint (n : ℕ) (g : List α → α → ℝ) :=
  iid P.w n (fun xs => avg P.w (g xs))

theorem linear (n : ℕ) (g h : List α → α → ℝ) (b c : ℝ) :
    joint P n (fun xs a => b*g xs a+c*h xs a) =
      b*joint P n g+c*joint P n h := by
  have scale (u : List α → ℝ) (d : ℝ) : iid P.w n (fun xs => d*u xs) = d*iid P.w n u := by
    simpa using iid_affine P.mass n u d 0
  have step (xs : List α) : avg P.w (fun a => b*g xs a+c*h xs a) =
      b*avg P.w (g xs)+c*avg P.w (h xs) := by
    simp only [avg,mul_add,sum_add_distrib,mul_sum]
    simp_rw [mul_left_comm _ b, mul_left_comm _ c]
  unfold joint
  simp_rw [step]
  rw [iid_add,scale,scale]

def reward (n r : ℕ) (k b c : ℝ) :=
  let L := P.polynomial.law
  P.m * (b * avg P.p (L.tail n r) + c * L.draws n (Law.threshold r)
    (fun f => avg P.w (fun a => min (P.fraction f a) (k/P.m))))

def x (r : ℕ) (xs : List α) (a : α) := hits r (xs.map P.s) (P.s a)

theorem one (n r : ℕ) (k b c : ℝ) :
    joint P n (fun xs a => b*x P r xs a+c*min k (x P r xs a)) = reward P n r k b c := by
  let f := fun xs => snapshot P.s xs (Law.threshold r)
  have pm : (0:ℝ) < P.m := by exact_mod_cast P.hm
  have rep (xs : List α) (a : α) :
      b*x P r xs a+c*min k (x P r xs a) =
        (P.m*b)*P.fraction (f xs) a+(P.m*c)*min (P.fraction (f xs) a) (k/P.m) := by
    unfold x f
    rw [hit_eq,mul_comm (P.m:ℝ) c,mul_assoc c, mul_min_of_nonneg _ _ pm.le,
      mul_div_cancel₀ _ pm.ne',min_comm k]
    ring
  simp_rw [rep]
  rw [linear]
  unfold joint f reward
  simp_rw [P.site_mean]
  rw [history P n _ (avg P.p),history P n _ (fun g => avg P.w (fun a => min (P.fraction g a) (k/P.m)))]
  change _ * P.polynomial.law.draws n _ (avg P.polynomial.law.p) + _ = _
  rw [Law.expected]
  simp only [mul_add,mul_assoc]
  rfl

def slot (n : ℕ) (k : ℝ) (p : Price) :=
  reward P n 1 k p.pair p.firstClip + reward P n 2 k (p.late-p.pair) p.secondClip

theorem payment (n : ℕ) (k : ℝ) (p : Price) :
    joint P n (fun xs a => p.pay k (x P 1 xs a) (x P 2 xs a)) = slot P n k p := by
  let g := fun xs a => p.pair*x P 1 xs a+p.firstClip*min k (x P 1 xs a)
  let h := fun xs a => (p.late-p.pair)*x P 2 xs a+p.secondClip*min k (x P 2 xs a)
  have e := linear P n g h 1 1
  have rep (xs : List α) (a : α) : p.pay k (x P 1 xs a) (x P 2 xs a) =
      1*g xs a+1*h xs a := by unfold Price.pay g h; ring
  simp_rw [rep]
  rw [e,one_mul,one_mul]
  unfold g h slot
  rw [one,one]

theorem expected_sum (p : ℕ → Price) (k : ℝ) (n : ℕ) :
    iid P.w n (fun xs => earned p k (xs.map P.s)) =
      ∑ i ∈ range n, slot P i k (p i) := by
  induction n with
  | zero => simp [iid,earned]
  | succ n ih =>
    let g := fun a xs => (p n).pay k (x P 1 xs a) (x P 2 xs a)
    have step (a : α) :
        iid P.w n (fun xs => earned p k ((a::xs).map P.s)) =
        iid P.w n (fun xs => earned p k (xs.map P.s)) + iid P.w n (g a) := by
      rw [← iid_add]
      apply le_antisymm <;> apply iid_mono (fun u => (P.pos u).le) <;>
        intro xs len <;> simp only [List.map_cons,earned,List.length_map,len,g,x,le_refl]
    rw [iid,sum_range_succ]
    simp_rw [step,ih]
    have e := exchange P.w n g
    change _ = joint P n (fun xs a => (p n).pay k (x P 1 xs a) (x P 2 xs a)) at e
    rw [payment] at e
    rw [← e]
    simp only [avg,mul_add,sum_add_distrib,← sum_mul,P.mass,one_mul]

/-- The remaining score comparison may use any lower bounds on clipped rewards. -/
theorem nonpositive {c : Cap} {p : ℕ → Price} (n : ℕ) (k base δ : ℝ)
    (ok : ∀ i < n, c.covers (p i))
    (bound : ∀ xs : List α, xs.length = n → base + earned p k (retain P.s xs) ≤ 280)
    (collision : (∑ u, P.w u^2) ≤ δ) (score : ι → ℝ)
    (lower : avg P.p score ≤ base + (∑ i ∈ range n, slot P i k (p i)) -
      280 - c.rate*P.m*n.choose 2*δ) : avg P.p score ≤ 0 := by
  have h := independent P.s P.size P.mass (fun u => (P.pos u).le) n k base ok bound
  have e := iid_affine P.mass n (fun xs => earned p k (xs.map P.s)) 1 base
  rw [expected_sum,one_mul] at e
  simp only [one_mul,add_comm _ base] at e
  rw [e] at h
  have pay := mul_le_mul_of_nonneg_left collision (mul_nonneg
    (mul_nonneg c.nonneg (Nat.cast_nonneg P.m)) (Nat.cast_nonneg (n.choose 2)))
  linarith only [lower,h,pay]

end
end RadiusHistory.Deletion
#print axioms RadiusHistory.Deletion.nonpositive
