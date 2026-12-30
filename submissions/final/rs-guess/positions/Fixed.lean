import Lean

namespace FixedOpening

def drawOK (n q allowance ticket : Nat) : Prop :=
  ticket * (allowance * ((2^40 + n - 1) / n))^q * 2^139 ≤
    1895 * 2^(64 + 40*q)

-- The agreement bounds are hypotheses of the pricing calculation.
theorem shortPrice :
    drawOK 7602176 15 (56000+20) 4889275328480 ∧
    ¬ drawOK 7602176 15 (56000+20) 4889275328481 ∧
    ¬ drawOK 7602176 15 (56000+20) 4902385640642 := by
  unfold drawOK
  decide +kernel

theorem fullPrice :
    drawOK (2^22) 17 (65000+658+20) 245154172248 ∧
    ¬ drawOK (2^22) 17 (65000+658+20) 245154172249 ∧
    ¬ drawOK (2^22) 17 (65000+658+20) 267698353477 := by
  unfold drawOK
  decide +kernel

theorem dimensions :
    12416 * 15204352 = 24832 * 7602176 ∧
    16384 * 2^23 = 32768 * 2^22 ∧
    12416 = 1552 * 2^3 ∧ 16384 = 2048 * 2^3 ∧
    12416 * 16 = 97 * 2048 ∧ 16384 * 16 = 128 * 2048 := by
  decide +kernel

end FixedOpening

namespace FixedOpening

theorem threeLayout :
    3*25*2560 ≤ 47*4096 ∧ 450*17 ≤ 2*4096 ∧
    26519+597 ≤ 7*4096 ∧
    57*4096+154331+9509 = 16*12416*2 ∧
    57*4096+154331 ≤ 95*4096 := by decide +kernel

def slot (i : Nat) := (i/2%12416*16 + i/24832)*2 + i%2
def recover (j : Nat) := (j/2%16*12416 + j/32)*2 + j%2

theorem shortLayout (i : Nat) (h : i < 97*4096) :
    slot i < 97*4096 ∧ recover (slot i) = i := by
  unfold recover slot
  have a : i / 2 / 12416 = i / 24832 := Nat.div_div_eq_div_mul i 2 12416
  have b : slot i / 2 / 16 = slot i / 32 := Nat.div_div_eq_div_mul _ 2 16
  unfold slot at b
  omega

end FixedOpening
