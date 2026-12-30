import RadiusL2Pair

namespace RadiusL2
open Finset RadiusHistory RadiusHistory.Deletion RadiusCollect
open scoped Classical
noncomputable section

def multi (c : ℕ) : ℝ := if 2 ≤ c then c else 0
def multimean (n : ℕ) (y : ℝ) := n*y*firstHit (n-1) y
def star (a b : ℝ) (c : ℕ) := if 2 ≤ c then a*c+b else 0
def starGain (a b : ℝ) (n : ℕ) (y : ℝ) := a*multimean n y+b*nextHit n y

variable {α ι : Type} [Fintype α] {w : α → ℝ} (s : α → Finset ι)

theorem expected_count (mass : ∑ a, w a = 1) (j : ι) (n : ℕ) :
    iid w n (fun xs => (Deletion.count (xs.map s) j:ℝ)) = n*avg w (flag s j) := by
  induction n with
  | zero => simp [iid,Deletion.count]
  | succ n ih =>
    rw [iid]
    have step (u : α) : iid w n (fun xs => (Deletion.count ((u::xs).map s) j:ℝ)) =
        1*flag s j u + n*avg w (flag s j) := by
      have h := iid_affine mass n (fun xs => (Deletion.count (xs.map s) j:ℝ)) 1 (flag s j u)
      simpa [Deletion.count,flag,ih,add_comm] using h
    simp_rw [step]
    rw [affine mass,Nat.cast_succ]
    ring

theorem expected_multi (hw : ∀ a, 0 ≤ w a) (mass : ∑ a, w a = 1)
    (j : ι) (n : ℕ) :
    iid w n (fun xs => multi (Deletion.count (xs.map s) j)) =
      multimean n (avg w (flag s j)) := by
  let S := sample hw mass n
  let c := fun a => (Deletion.count ((S.path a).map s) j:ℝ)
  have e (i : ℕ) : avg S.weights (fun a => late s j i (S.path a)) =
      tail n i (avg w (flag s j)) :=
    (S.law (late s j i)).trans (tail_eq s mass j n i)
  have f : avg S.weights c = n*avg w (flag s j) :=
    (S.law (fun xs => (Deletion.count (xs.map s) j:ℝ))).trans (expected_count s mass j n)
  have rep (a) : multi (Deletion.count ((S.path a).map s) j) =
      c a - (late s j 1 (S.path a) - late s j 2 (S.path a)) := by
    unfold multi c late
    generalize Deletion.count ((S.path a).map s) j = r
    rcases r with _|_|r <;> simp
  rw [← S.law]
  simp only [rep]
  rw [Law.avg_sub,Law.avg_sub,f,e,e,tail_mass]
  simp only [Nat.choose_one_right,pow_one,multimean,firstHit]
  ring

theorem expected_star (hw : ∀ a, 0 ≤ w a) (mass : ∑ a, w a = 1)
    (a b : ℝ) (j : ι) (n : ℕ) :
    iid w n (fun xs => star a b (Deletion.count (xs.map s) j)) =
      starGain a b n (avg w (flag s j)) := by
  let S := sample hw mass n
  have rep (u) : star a b (Deletion.count ((S.path u).map s) j) =
      a*multi (Deletion.count ((S.path u).map s) j)+b*late s j 2 (S.path u) := by
    unfold star multi late
    split <;> simp
  rw [← S.law]
  simp only [rep]
  rw [avg_add,Law.avg_mul,Law.avg_mul,S.law (fun xs => multi (Deletion.count (xs.map s) j)),
    S.law (late s j 2),expected_multi s hw mass]
  have e := (tail_eq s mass j n 2).trans (tail_two n _)
  unfold chance at e
  rw [e]
  rfl

end
end RadiusL2
#print axioms RadiusL2.expected_star
