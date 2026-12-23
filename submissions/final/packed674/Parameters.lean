import Std

/- Standalone arithmetic obligations for the terminal experiment. No assumptions
   about an oracle, a list theorem, or the compiled verifier are discharged here. -/
namespace Packed674

structure Row where
  n : Nat
  height : Nat
  draws : Nat
  threshold : Nat
  degree : Nat
  agreement : Nat
  delta : Nat
  p : Nat
  retained : Nat
  loss : Nat
  bits : Nat
  short : Nat
  shortest : Nat

def rows : List Row :=
  [⟨8388608,23,18,1241277175149,32773,139937,658,7,2^17,50,65,6,3⟩,
   ⟨4194304,22,13,19231137994910,2051,11748,49,4,2^23,83,66,3,0⟩,
   ⟨2359296,22,10,21333302637708,131,1089,21,3,2^22,114,70,2,0⟩]

def ceilDiv (a b : Nat) := (a+b-1)/b

def Row.ok (r : Row) : Bool :=
  let k := r.degree+1
  let w := ceilDiv (r.n*k) r.agreement
  let x := (r.p+1)^(r.p+1)
  let bad := (r.agreement + r.delta + 20) * ceilDiv (2^40) r.n
  let price := 2^130 * bad^r.draws
  let budget := 2^(64+40*r.draws)
  decide (2^(r.height-1) < r.n ∧ r.n ≤ 2^r.height ∧
    r.draws ≤ 4+4*6 ∧ r.shortest ≤ r.short ∧ r.short < r.height ∧
    r.delta = 7*(2^r.short-1) + 31*(2^r.shortest-1) ∧
    (r.n+r.delta)^r.draws ≤ 2*r.n^r.draws ∧
    1000*(r.p^r.p*k+x) ≤ r.loss*x*k ∧
    r.n*k ≤ w*r.agreement ∧ r.retained*w^(r.p+1) ≤ (2^r.bits+1)*k^(r.p+1) ∧
    (2^15*2^r.bits)^2*(r.degree+6)^4*2^168 ≤ (2^128)^4 ∧
    0 < r.threshold ∧ r.threshold*price ≤ budget ∧ budget < (r.threshold+1)*price)

theorem shapes_and_position_bounds : rows.all Row.ok = true := by decide +kernel

def Row.depthOK (r : Row) (d : Nat) : Bool :=
  let width := if r.height-d < r.shortest then 29 else 30
  let passing := 33*2^51*r.threshold+4440
  let load := ceilDiv (33*12*2^56*r.threshold) (32*2^d) +
    ceilDiv (33*12*4*passing) (32*2^d) + 8880
  decide (2^139*load ≤ 1893*2^(8*width))

theorem load_bounds :
    (rows.all fun r => (List.range r.short).all fun k => r.depthOK (r.height-k)) = true := by
  decide +kernel

def priceOK (c : Nat) : Bool :=
  let t := 1895*2^53/c
  decide (0 < t ∧ t < 2^64 ∧ t*c*2^139 ≤ 1895*(2^64*2^128))

theorem fold_and_batch_prices :
    [6889,8286,9846,13152,13267,128,139,156,211,259,11,15,17,23,30,4,30,23].all
      priceOK = true := by decide +kernel

-- Cross-multiplied form of ProbePath.mass. Each successive seed costs
-- another factor Q/g and introduces one extra probe.
def seedBound (d bits g : Nat) (cuts : List Nat) : Bool :=
  let Q : Nat := 2^128
  let triples := Q^2 * (Q^2-1) * (Q^2-2)
  let (num,den) := cuts.zipIdx.foldl (fun (a,b) (c,i) =>
    let t := (c+2)*Q
    let k := 6+i
    let m := 3-i
    let u := triples * (2^bits)^3 * (d+1+m)^k * Q^i
    let v := t*(t-1)*(t-2*Q)*Q^k*g^i
    (a*v+b*u,b*v)) (0,1)
  decide (0 < den ∧ num*Q ≤ den*g)

theorem seed_bounds :
    seedBound 32773 65 6889 [1395,2955,6261,13265] = true ∧
    seedBound 2051 66 128 [9,26,81,257] = true ∧
    seedBound 131 70 11 [2,4,10,28] = true := by decide +kernel

-- A direct substitution of the unpruned lists in #674's lamOKT cannot work.
theorem need_pruning (t : Nat) (ht : 0 < t) :
    1895*2^64 < 2048*(21+6)*2^66*t := by
  exact Nat.lt_of_lt_of_le (by decide : 1895*2^64 < 2048*(21+6)*2^66*1)
    (Nat.mul_le_mul_left _ ht)

end Packed674
