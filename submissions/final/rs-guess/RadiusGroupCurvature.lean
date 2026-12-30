import RadiusGroupChord

namespace RadiusCollect
noncomputable section

def firstHit (n : ℕ) (x : ℝ) := 1-(1-x)^n
def nextHit (n : ℕ) (x : ℝ) := firstHit n x - n*x*(1-x)^(n-1)
def secondMass (n : ℕ) (x : ℝ) := (n:ℝ)*(n-1:ℕ)*(1-x)^(n-2)
def thirdMass (n : ℕ) (x : ℝ) := (n:ℝ)*(n-1:ℕ)*(n-2:ℕ)*x*(1-x)^(n-3)

theorem power_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun z => (1-z)^n) (-(n:ℝ)*(1-x)^(n-1)) x := by
  convert ((hasDerivAt_id' x).const_sub 1).pow n using 1
  ring

theorem first_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (firstHit n) (n*(1-x)^(n-1)) x := by
  convert (power_deriv n x).const_sub 1 using 1
  · rfl
  ring

theorem first_twice (n : ℕ) :
    Twice (firstHit n) (fun x => n*(1-x)^(n-1)) (fun x => -secondMass n x) := by
  refine ⟨first_deriv n,fun x => ?_⟩
  convert (power_deriv (n-1) x).const_mul (n:ℝ) using 1
  rw [Nat.sub_sub]
  unfold secondMass
  ring

theorem next_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (nextHit n) (x*secondMass n x) x := by
  convert (first_deriv n x).sub
    (((hasDerivAt_id' x).const_mul (n:ℝ)).mul (power_deriv (n-1) x)) using 1
  · rfl
  rw [Nat.sub_sub]
  unfold secondMass
  ring

theorem next_twice (n : ℕ) :
    Twice (nextHit n) (fun x => x*secondMass n x)
      (fun x => secondMass n x - thirdMass n x) := by
  refine ⟨next_deriv n,fun x => ?_⟩
  convert (hasDerivAt_id' x).mul
    ((power_deriv (n-2) x).const_mul ((n:ℝ)*(n-1:ℕ))) using 1
  · rfl
  rw [Nat.sub_sub]
  unfold secondMass thirdMass
  ring

end
end RadiusCollect
#print axioms RadiusCollect.next_twice
