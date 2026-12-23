import Parameters

namespace Packed674.TerminalSchedule

-- All variants use a 21-bit stack, four extension limbs per packed
-- coefficient and four folds per level. Only the last domain changes.
def first : Row :=
  ⟨8388608,23,17,20807050464,32773,139937,658,7,2^17,50,65,6,3⟩
def middle : Row :=
  ⟨4194304,22,12,54181661054,2051,11748,49,4,2^23,83,66,3,0⟩
def last : Row :=
  ⟨4194304,22,9,316062102884,131,1331,21,3,2^22,114,70,2,0⟩

def options : List Row := rows ++ [first, middle, last]

theorem arithmetic : options.all Row.ok = true := by decide +kernel

theorem loads : (options.all fun r =>
    (List.range r.short).all fun k => r.depthOK (r.height-k)) = true := by decide +kernel

-- Existing domain-log grouping and layer expansion counters suffice.
theorem counters : (options.all fun r =>
    let extra := if r.degree = 32773 then 3 else if r.degree = 2051 then 2 else 1
    let groups := if r.degree = 32773 then 2^21 else 2^20
    decide (r.n ≤ 4 * groups ∧ r.n ≤ 2^23 ∧ 4 + 6*(extra-1) < r.draws ∧
      r.draws ≤ 4 + 6*extra)) = true := by decide +kernel

-- Reuse the release cutoffs, degrees and list bounds. Add the smaller
-- switching prices for the shorter first and middle schedules.
theorem seeds :
    seedBound 32773 65 6889 [1395,2955,6261,13265] = true ∧
    seedBound 2051 66 128 [9,26,81,257] = true ∧
    seedBound 131 70 11 [2,4,10,28] = true := seed_bounds

theorem prices :
    [6889,8286,9846,13152,13267,128,139,156,211,259,11,15,17,23,30,4,27,26,22,21].all
      priceOK = true := by decide +kernel

def fixed (x y z : Nat) := 6208 + (11416-6224) + (x+y)*256 + z*240

theorem sizes :
    fixed 18 13 10 = 21736 ∧ fixed 18 13 last.draws = 21496 ∧
    fixed 18 middle.draws last.draws = 21240 ∧
    fixed first.draws middle.draws 10 = 21224 ∧
    fixed first.draws middle.draws last.draws = 20984 := by decide +kernel

end Packed674.TerminalSchedule
